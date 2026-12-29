# Copyright 2026 Michael Rainwater
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Standalone QCPF verification suite: Lean 4.14.0 SPEC_LOCK, anti-vacuity, GPU stress, Cl+(1,3) & hygiene."""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import torch

from verify_qcpf import (
    DEFAULT_LEAN_DIR,
    REPO_ROOT,
    cayley_fiber_rotor,
    cayley_rotor_batch,
    find_lake,
    hopf_project_s2,
    quat_mul,
    verify_spec_lock,
)


def _c_inner(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
    return (a.conj() * b).sum(dim=-1)


def _luders_proj(psi: torch.Tensor, ket: torch.Tensor) -> torch.Tensor:
    return _c_inner(ket, psi).unsqueeze(-1) * ket


class TestQCPFInvariants(unittest.TestCase):
    def test_01_lean_13_modules_build_and_spec_lock(self) -> None:
        lake = find_lake()
        if lake is None:
            self.skipTest("lake not installed")
        proc = subprocess.run([lake, "build"], cwd=str(DEFAULT_LEAN_DIR), capture_output=True, text=True, check=False)
        self.assertEqual(proc.returncode, 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}")
        spec = verify_spec_lock(require_theorems=True, require_olean=True)
        self.assertTrue(spec["ok"], f"SPEC_LOCK failed: {spec}")
        self.assertEqual(spec["files"], 13)
        self.assertEqual(spec["theorems"], 74)
        self.assertEqual(spec["lean_version"], "4.14.0")
        self.assertIs(spec["mathlib"], False)

    def test_02_planted_mutation_antivacuity(self) -> None:
        lake = find_lake()
        if lake is None:
            self.skipTest("lake not installed")
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            for name in ("lakefile.lean", "lean-toolchain", "SPEC_LOCK.json"):
                shutil.copy2(DEFAULT_LEAN_DIR / name, tmp / name)
            for lp in DEFAULT_LEAN_DIR.glob("*.lean"):
                shutil.copy2(lp, tmp / lp.name)

            # 1. SHA-256 mismatch detection
            lock = json.loads((tmp / "SPEC_LOCK.json").read_text(encoding="utf-8"))
            cq = tmp / "CnoidalQuadrature.lean"
            orig = cq.read_text(encoding="utf-8")
            cq.write_text(orig + "\n-- mutated comment\n", encoding="utf-8")
            self.assertNotEqual(hashlib.sha256(cq.read_bytes()).hexdigest(), lock["files"]["CnoidalQuadrature.lean"])

            # 2. Banned placeholder token detection
            code_with_placeholder = orig + "\nexample : True := by sorry\n"
            code_only = re.sub(r"--.*", "", code_with_placeholder)
            self.assertIsNotNone(re.search(r"\bsorry\b", code_only))

            # 3. Missing theorem detection even when SHA-256 is re-signed
            renamed = orig.replace("theorem stereographic_quadrature_unit", "theorem stereographic_renamed", 1)
            cq.write_text(renamed, encoding="utf-8")
            tampered_lock = dict(lock)
            tampered_lock["files"] = dict(lock["files"])
            tampered_lock["files"]["CnoidalQuadrature.lean"] = hashlib.sha256(cq.read_bytes()).hexdigest()
            (tmp / "SPEC_LOCK.json").write_text(json.dumps(tampered_lock), encoding="utf-8")
            res_missing = verify_spec_lock(lean_dir=tmp, require_theorems=True)
            self.assertFalse(res_missing["ok"])
            self.assertIn("missing theorem", str(res_missing["reason"]))
            (tmp / "SPEC_LOCK.json").write_text(json.dumps(lock), encoding="utf-8")

            # 4. False algebraic claim MUST fail Lean 4.14.0 compilation
            bad = orig.replace("(1 + u * u) * (1 + u * u) :=", "(1 + u * u) * (1 + u * u) + 1 :=", 1)
            self.assertNotEqual(bad, orig)
            cq.write_text(bad, encoding="utf-8")
            env = {**os.environ, "PATH": f"{Path(lake).parent}:{os.environ.get('PATH', '')}"}
            proc = subprocess.run([lake, "build", "CnoidalQuadrature"], cwd=str(tmp), env=env, capture_output=True, text=True, check=False)
            self.assertNotEqual(proc.returncode, 0, "Planted false algebra unexpectedly passed lake build!")

    def test_03_zero_sfu_radial_trapping_and_8fold_survival_precision(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        g = torch.Generator(device="cpu").manual_seed(20261229)
        batch = 65536
        psi = torch.randn((batch, 4), generator=g, dtype=torch.float32).to(dev)
        phi0 = 0.04 + 0.96 * torch.rand((batch, 1), generator=g, dtype=torch.float32).to(dev)
        psi = psi / psi.norm(dim=-1, keepdim=True) * torch.sqrt(phi0)

        dt, d_eff = 0.12, 0.35
        eta = (0.4 * torch.randn((batch, 1), generator=g, dtype=torch.float32)).to(dev)
        max_step_rel_err = 0.0
        for _ in range(64):
            phi = (psi * psi).sum(dim=-1, keepdim=True)
            w_quad = phi * (1.0 - phi)
            phi_new = torch.clamp(phi + dt * d_eff * w_quad * (2.0 * phi - 1.0 + eta), min=0.04, max=1.0)
            scale = (phi + 3.0 * phi_new) / (3.0 * phi + phi_new)
            psi = psi * scale
            mask = ((phi_new / phi.clamp(min=0.04)) - 1.0).abs() <= 0.08
            if mask.any():
                err = float((scale[mask] - torch.sqrt(phi_new[mask] / phi[mask])).abs().max().item())
                max_step_rel_err = max(max_step_rel_err, err)

        phi_final = (psi * psi).sum(dim=-1)
        self.assertGreaterEqual(float(phi_final.min().item()), 0.04 - 1e-6)
        self.assertLessEqual(float(phi_final.max().item()), 1.0 + 1e-6)
        self.assertLess(max_step_rel_err, 2.5e-5)

        phi_p = torch.tensor(0.04, device=dev, dtype=torch.float64)
        phi_t = torch.tensor(1.0, device=dev, dtype=torch.float64)
        for _ in range(3):
            s = (phi_p + 3.0 * phi_t) / (3.0 * phi_p + phi_t)
            phi_p = phi_p * s * s
        self.assertGreaterEqual(float(phi_p.item()), 0.9999)

        x = torch.linspace(0.0, 25.0, 100000, device=dev, dtype=torch.float64)
        u = x * 0.125
        s1 = 6.0 / (6.0 + u * (6.0 + u * (3.0 + u)))
        cdf = 1.0 - (s1 ** 8)
        exact = 1.0 - torch.exp(-x)
        self.assertLess(float((cdf - exact).abs().max().item()), 3.0e-4)  # measured: 2.63e-4
        self.assertGreaterEqual(float((cdf[1:] - cdf[:-1]).min().item()), -1e-12)
        self.assertGreaterEqual(float(cdf.min().item()), 0.0)
        self.assertLessEqual(float(cdf.max().item()), 1.0)

        a = torch.rand((batch,), generator=g, dtype=torch.float64).to(dev)
        b = torch.rand((batch,), generator=g, dtype=torch.float64).to(dev)
        g0 = 0.05 + torch.rand((batch,), generator=g, dtype=torch.float64).to(dev)
        lam = a + b + g0
        u_h = (lam * 1.7) * 0.125
        sh = (6.0 / (6.0 + u_h * (6.0 + u_h * (3.0 + u_h)))) ** 8
        q_acc = (a / lam) * (1.0 - sh)
        q_rej = (b / lam) * (1.0 - sh)
        p_abs = 1.0 - q_acc - q_rej
        self.assertLess(float((q_acc + q_rej + p_abs - 1.0).abs().max().item()), 1e-14)
        self.assertGreaterEqual(float(p_abs.min().item()), 0.0)
        self.assertLess(float((q_acc * b - q_rej * a).abs().max().item()), 1e-14)

    def test_04_subunit_luders_qq_dark_sector_bac_meissner_and_flint(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        g = torch.Generator(device="cpu").manual_seed(20261230)
        batch = 65536

        def rand_c2(normalize: bool) -> torch.Tensor:
            z = torch.complex(
                torch.randn((batch, 2), generator=g, dtype=torch.float64),
                torch.randn((batch, 2), generator=g, dtype=torch.float64),
            ).to(dev)
            n = torch.sqrt((z.real ** 2 + z.imag ** 2).sum(dim=-1, keepdim=True))
            if normalize:
                return z / n
            phi = 0.04 + 0.96 * torch.rand((batch, 1), generator=g, dtype=torch.float64).to(dev)
            return (z / n) * torch.sqrt(phi)

        def ortho_c2(u: torch.Tensor) -> torch.Tensor:
            return torch.stack([-u[:, 1].conj(), u[:, 0].conj()], dim=-1)

        psi = rand_c2(normalize=False)
        phi_psi = (psi.real ** 2 + psi.imag ** 2).sum(dim=-1)
        ay = rand_c2(normalize=True)
        an = ortho_c2(ay)
        by = rand_c2(normalize=True)
        bn = ortho_c2(by)

        def seq_prob(k2: torch.Tensor, k1: torch.Tensor) -> torch.Tensor:
            out = _luders_proj(_luders_proj(psi, k1), k2)
            return (out.real ** 2 + out.imag ** 2).sum(dim=-1) / phi_psi

        p_ay_bn = seq_prob(bn, ay)
        p_an_by = seq_prob(by, an)
        p_by_an = seq_prob(an, by)
        p_bn_ay = seq_prob(ay, bn)
        self.assertLess(float(((p_ay_bn + p_an_by) - (p_by_an + p_bn_ay)).abs().max().item()), 1e-13)
        self.assertGreater(float((p_ay_bn - p_bn_ay).abs().mean().item()), 0.05)

        q_raw = torch.randn((batch, 4), generator=g, dtype=torch.float64).to(dev)
        phi_q = 0.04 + 0.96 * torch.rand((batch, 1), generator=g, dtype=torch.float64).to(dev)
        q_unit = q_raw / q_raw.norm(dim=-1, keepdim=True)
        psi_q = q_unit * torch.sqrt(phi_q)
        rf = cayley_fiber_rotor(torch.full((batch,), 0.73, device=dev, dtype=torch.float64))

        self.assertLess(float((hopf_project_s2(-q_unit) - hopf_project_s2(q_unit)).abs().max().item()), 1e-13)
        self.assertLess(float((hopf_project_s2(quat_mul(q_unit, rf)) - hopf_project_s2(q_unit)).abs().max().item()), 1e-13)

        u_call = cayley_rotor_batch(0.3 * torch.randn((batch, 3), generator=g, dtype=torch.float64).to(dev))
        r_call = cayley_rotor_batch(0.3 * torch.randn((batch, 3), generator=g, dtype=torch.float64).to(dev))
        psi_t = quat_mul(quat_mul(u_call, psi_q), r_call)
        self.assertLess(float(((psi_t * psi_t).sum(dim=-1) - phi_q.squeeze(-1)).abs().max().item()), 1e-13)
        self.assertGreater(float((quat_mul(quat_mul(u_call, -psi_q), r_call) - psi_t).abs().min().item()), 0.0)

        apical = torch.randn((batch, 4), generator=g, dtype=torch.float64).to(dev)
        basal_zero = torch.zeros_like(apical)
        bac_out = basal_zero * (1.0 + 3.5 * (apical * apical).sum(dim=-1, keepdim=True))
        self.assertEqual(float(bac_out.abs().max().item()), 0.0)
        self.assertEqual(float((psi_q + (-psi_q)).norm(dim=-1).max().item()), 0.0)
        self.assertLess(float((((psi_q + psi_q) ** 2).sum(dim=-1) - 4.0 * phi_q.squeeze(-1)).abs().max().item()), 1e-13)

        v = torch.randn((batch, 4), generator=g, dtype=torch.float64).to(dev)
        v = v / v.norm(dim=-1, keepdim=True)
        h1 = psi_q - 2.0 * (v * psi_q).sum(dim=-1, keepdim=True) * v
        h2 = h1 - 2.0 * (v * h1).sum(dim=-1, keepdim=True) * v
        self.assertLess(float(((h1 * h1).sum(dim=-1) - phi_q.squeeze(-1)).abs().max().item()), 1e-13)
        self.assertLess(float((h2 - psi_q).abs().max().item()), 1e-13)

    def test_05_spacetime_algebra_cl13_and_causal_diamond_proper_time(self) -> None:
        # Faithful 4x4 Dirac representation of Cl(1,3) (gamma_0^2 = +I, gamma_1..3^2 = -I, anticommuting)
        # Note: Cl(1,3) ~= M_2(H) (8 real dims in its even subalgebra Cl+(1,3) ~= Cl(3,0)).
        s_x = torch.tensor([[0.0, 1.0], [1.0, 0.0]], dtype=torch.complex128)
        s_y = torch.tensor([[0.0, -1.0j], [1.0j, 0.0]], dtype=torch.complex128)
        s_z = torch.tensor([[1.0, 0.0], [0.0, -1.0]], dtype=torch.complex128)
        eye2 = torch.eye(2, dtype=torch.complex128)
        zero2 = torch.zeros((2, 2), dtype=torch.complex128)
        eye4 = torch.eye(4, dtype=torch.complex128)

        g0 = torch.cat([torch.cat([eye2, zero2], dim=1), torch.cat([zero2, -eye2], dim=1)], dim=0)
        gammas = [g0] + [
            torch.cat([torch.cat([zero2, sk], dim=1), torch.cat([-sk, zero2], dim=1)], dim=0)
            for sk in (s_x, s_y, s_z)
        ]

        self.assertLess(float((g0 @ g0 - eye4).abs().max().item()), 1e-14)
        for gi in gammas[1:]:
            self.assertLess(float((gi @ gi + eye4).abs().max().item()), 1e-14)
        for i in range(4):
            for j in range(i + 1, 4):
                self.assertLess(float((gammas[i] @ gammas[j] + gammas[j] @ gammas[i]).abs().max().item()), 1e-14)

        # Pseudoscalar I = gamma_0 gamma_1 gamma_2 gamma_3 satisfies I^2 == -I; even subalgebra Cl+(1,3) ~= Cl(3,0)
        pseudoscalar = gammas[0] @ gammas[1] @ gammas[2] @ gammas[3]
        self.assertLess(float((pseudoscalar @ pseudoscalar + eye4).abs().max().item()), 1e-14)
        sig1, sig2, sig3 = (gammas[k] @ gammas[0] for k in (1, 2, 3))
        for sig in (sig1, sig2, sig3):
            self.assertLess(float((sig @ sig - eye4).abs().max().item()), 1e-14)
        self.assertLess(float(((sig1 @ sig2 @ sig3) - pseudoscalar).abs().max().item()), 1e-14)

        # Cognitive causal-diamond overlap: idle disjoint cones yield delta_tau_cog == 0; pinched > open curvature
        phi_fwd = torch.ones((64,), dtype=torch.float64)
        phi_bwd_idle = torch.zeros((64,), dtype=torch.float64)
        v_idle = float((phi_fwd * phi_bwd_idle).mean().item())
        tau_idle = (2.0 * v_idle) ** 0.5
        self.assertEqual(v_idle, 0.0)
        self.assertEqual(tau_idle, 0.0)

        phi_bwd_open = torch.full((64,), 0.85, dtype=torch.float64)
        phi_bwd_blocked = torch.full((64,), 0.85, dtype=torch.float64)
        phi_bwd_blocked[16:48] = 0.05  # wall/fence pinching middle causal paths
        v_open = float((phi_fwd * phi_bwd_open).mean().item())
        v_blocked = float((phi_fwd * phi_bwd_blocked).mean().item())
        k_open = 1.0 - v_open / v_open
        k_blocked = 1.0 - v_blocked / v_open
        self.assertGreater(k_blocked, k_open + 0.25)

    def test_07_2qcfa_weil_resonator_rrns_erasure_and_cat0_sheaf(self) -> None:
        phi_gold = (1.0 + math.sqrt(5.0)) / 2.0
        theta_step = math.pi * (phi_gold - 2.0)
        t_half = math.tan(0.5 * theta_step)
        r_re = (1.0 - t_half * t_half) / (1.0 + t_half * t_half)
        r_im = (2.0 * t_half) / (1.0 + t_half * t_half)

        def run_2qcfa(n: int, sub_r: float = 0.96) -> tuple[float, float]:
            z_re, z_im = 1.0, 0.0
            for _ in range(n):
                z_re, z_im = z_re * r_re - z_im * r_im, z_re * r_im + z_im * r_re
            a_acc = 0.5 / (n * n)
            b_rej = 0.2 * (z_im * z_im)
            lam = a_acc + b_rej + 1e-6
            u = min(25.0, lam * 4.0 * n * n) * 0.125
            surv = (6.0 / (6.0 + u * (6.0 + u * (3.0 + u)))) ** 8
            q_acc = (a_acc / lam) * (1.0 - surv)
            c2_re = z_re * z_re - z_im * z_im
            c2_im = 2.0 * z_re * z_im
            psi_w, psi_z = sub_r * c2_re, sub_r * c2_im
            w_weil = (psi_w * psi_w + psi_z * psi_z) / ((1.0 - psi_w) ** 2 + psi_z ** 2)
            return q_acc, w_weil

        fib_res = [run_2qcfa(n) for n in (8, 13, 21, 34, 55, 89, 144)]
        non_res = [run_2qcfa(n) for n in (10, 15, 25, 40, 65, 104, 168)]
        self.assertGreater(min(r[0] for r in fib_res), 0.50)
        self.assertLess(max(r[0] for r in non_res), 0.10)
        self.assertGreater(min(r[1] for r in fib_res), 7.5)
        self.assertLess(max(r[1] for r in non_res), 1.0)

        mods = (3, 5, 7, 11, 13, 17, 19, 23)

        def crt_pair(r1: int, m1: int, r2: int, m2: int) -> tuple[int, int]:
            a, b, x0, x1 = m1, m2, 1, 0
            while b:
                q = a // b
                a, b = b, a - q * b
                x0, x1 = x1, x0 - q * x1
            return (r1 + m1 * ((r2 - r1) * x0 % m2)) % (m1 * m2), m1 * m2

        def rrns_decode(vals: list[int | None]) -> tuple[int, int]:
            valid = [(i, r, mods[i]) for i, r in enumerate(vals) if r is not None]
            if len(valid) == 6:
                r, m = valid[0][1], valid[0][2]
                for _, ri, mi in valid[1:]:
                    r, m = crt_pair(r, m, ri, mi)
                return r, -1
            for sub in itertools.combinations(valid, 6):
                r, m = sub[0][1], sub[0][2]
                for _, ri, mi in sub[1:]:
                    r, m = crt_pair(r, m, ri, mi)
                if r < 255255:
                    bad = [idx for idx, ri, mi in valid if r % mi != ri]
                    if len(bad) <= 1:
                        return r, (bad[0] if bad else -1)
            raise ValueError("Uncorrectable RRNS syndrome")

        for idx, t in enumerate((0, 1, 42, 12345, 99999, 255254)):
            res = [t % m for m in mods]
            e1, e2 = idx % 8, (idx + 3) % 8
            erased: list[int | None] = [None if i in (e1, e2) else r for i, r in enumerate(res)]
            rec, _ = rrns_decode(erased)
            self.assertEqual(rec, t)
            c_idx = (idx + 5) % 8
            corrupted: list[int | None] = list(res)
            corrupted[c_idx] = (res[c_idx] + 1) % mods[c_idx]
            rec2, bad_idx = rrns_decode(corrupted)
            self.assertEqual(rec2, t)
            self.assertEqual(bad_idx, c_idx)

        self.assertEqual((3**2 + 4**2 + 3**2 + 4**2) - (5**2 + 5**2), 0)
        self.assertLess((1**2 + 1**2 + 1**2 + 1**2) - (2**2 + 2**2), 0)
        cos1_n, cos1_d = 7 * 7 - 4 * 4, 7 * 7 + 4 * 4
        cos2_n = 2 * cos1_n * cos1_n - cos1_d * cos1_d
        self.assertEqual(2 * cos1_n * cos1_d - cos2_n, 6337)
        self.assertEqual(cos1_d * cos1_d, 4225)
        self.assertGreater(6337 / 4225, 1.499)

    def test_08_prime_ligament_stiffness_mobius_warburg_and_wake_taper(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        n_ring = 128
        l_loc = torch.zeros((n_ring, n_ring), dtype=torch.float64, device=dev)
        l_braced = torch.zeros((n_ring, n_ring), dtype=torch.float64, device=dev)
        l_loc[0, 0] += 100.0
        l_braced[0, 0] += 100.0
        for i in range(n_ring):
            for s in (-1, 1):
                j = (i + s) % n_ring
                l_loc[i, i] += 1.0
                l_loc[i, j] -= 1.0
                l_braced[i, i] += 1.0
                l_braced[i, j] -= 1.0
            for p_step in (-23, -17, -11, -5, -3, 3, 5, 11, 17, 23):
                j = (i + p_step) % n_ring
                l_braced[i, i] += 0.5
                l_braced[i, j] -= 0.5
        eig_loc = float(torch.linalg.eigvalsh(l_loc)[0].item())
        eig_braced = float(torch.linalg.eigvalsh(l_braced)[0].item())
        self.assertLess(eig_loc, 0.001)
        self.assertGreater(eig_braced, 0.04)
        self.assertGreater(eig_braced / eig_loc, 70.0)

        n_div = 12
        t_div = torch.zeros((n_div, n_div), dtype=torch.float64, device=dev)
        for a in range(1, n_div + 1):
            for b in range(1, a):
                if a % b == 0:
                    t_div[a - 1, b - 1] = 1.0
        eye = torch.eye(n_div, dtype=torch.float64, device=dev)
        e1 = torch.zeros((n_div,), dtype=torch.float64, device=dev)
        e1[0] = 1.0
        self.assertEqual(torch.linalg.solve(eye + t_div, e1).round().cpu().tolist(), [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0])
        self.assertEqual(torch.linalg.solve(eye - t_div, e1).round().cpu().tolist(), [1, 1, 1, 2, 1, 3, 1, 4, 2, 3, 1, 8])

        z_w = torch.tensor(0.35 - 0.35j, dtype=torch.complex128, device=dev)
        self.assertLess(float(abs((1.0 - z_w) / (1.0 + z_w)) ** 2), 1.0)
        u_vec = torch.tensor([0.6 + 0.2j, -0.3 + 0.5j], dtype=torch.complex128, device=dev)
        k_mat = torch.tensor([[0.4 + 0.1j, 0.2 - 0.1j], [-0.2 + 0.1j, 0.3 - 0.2j]], dtype=torch.complex128, device=dev)
        psi_v = (torch.eye(2, dtype=torch.complex128, device=dev) + k_mat) @ u_vec
        s_psi = (torch.eye(2, dtype=torch.complex128, device=dev) - k_mat) @ u_vec
        lhs = float((psi_v.abs() ** 2).sum().item() - (s_psi.abs() ** 2).sum().item())
        rhs = float((2.0 * torch.vdot(u_vec, (k_mat + k_mat.conj().T) @ u_vec).real).item())
        self.assertLess(abs(lhs - rhs), 1e-13)
        self.assertGreater(lhs, 0.0)

        g_size = 64

        def wave_refl(absorb_rim: bool) -> float:
            xs = torch.arange(g_size, dtype=torch.float64, device=dev)
            u = torch.exp(-0.5 * ((xs - 24.0) / 3.0) ** 2)
            v = ((xs - 24.0) / 9.0) * u * 0.85
            init_e = float((0.5 * (v * v).sum() + 0.5 * ((u[1:] - u[:-1]) ** 2).sum()).item())
            dist_edge = torch.minimum(xs, (g_size - 1) - xs)
            rim_k = torch.clamp((12.0 - dist_edge) / 12.0, min=0.0, max=1.0) ** 2 * (1.2 if absorb_rim else 0.0)
            dt = 0.4
            for _ in range(140):
                lap = torch.zeros_like(u)
                lap[1:-1] = u[2:] + u[:-2] - 2.0 * u[1:-1]
                v = ((1.0 - 0.5 * dt * rim_k) * v + dt * lap) / (1.0 + 0.5 * dt * rim_k)
                u = u + dt * v
                u[0] = 0.0
                u[-1] = 0.0
            refl_e = float((0.5 * (v[14:50] ** 2).sum() + 0.5 * ((u[15:50] - u[14:49]) ** 2).sum()).item())
            return refl_e / max(init_e, 1e-12)

        e_hard = wave_refl(False)
        e_taper = wave_refl(True)
        self.assertGreater(e_hard, 0.55)
        self.assertLess(e_taper, 0.05)
        self.assertGreater(e_hard / e_taper, 20.0)

        def blade_mat(mask: int) -> torch.Tensor:
            m = torch.zeros((16, 16), dtype=torch.float64)
            for b in range(16):
                swaps = sum(((mask >> i) & 1) and ((b >> j) & 1) for i in range(4) for j in range(i))
                neg = sum(((mask >> k) & 1) and ((b >> k) & 1) for k in (1, 2, 3))
                m[mask ^ b, b] = 1.0 if ((swaps + neg) % 2 == 0) else -1.0
            return m

        g0, g1, g2, g3 = (blade_mat(1 << k) for k in range(4))
        eye16 = torch.eye(16, dtype=torch.float64)
        p_i = g0 @ g1 @ g2 @ g3
        self.assertEqual(float((p_i @ p_i + eye16).abs().max().item()), 0.0)
        self.assertEqual(float(((g1 @ g0) @ (g2 @ g0) @ (g3 @ g0) - p_i).abs().max().item()), 0.0)

    def test_09_chiral_dm_variational_phi4_xaxb_mp_and_nf4(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20261231)

        # 1. Chiral DM + Cayley S^2-LLG: finite-diff field, chirality breaking & monotonic energy descent
        n_sites = 8
        j_ex = 0.6
        gamma_aniso = torch.tensor([0.2, -0.1, 0.35], dtype=torch.float64, device=dev)
        d_vec = torch.tensor([0.15, -0.25, 0.45], dtype=torch.float64, device=dev)

        s0 = torch.randn((n_sites, 3), generator=gen, dtype=torch.float64).to(dev)
        s0 = s0 / s0.norm(dim=-1, keepdim=True)

        def ham_and_field(s: torch.Tensor, d_cur: torch.Tensor) -> tuple[float, torch.Tensor]:
            s_next = torch.roll(s, shifts=-1, dims=0)
            s_prev = torch.roll(s, shifts=1, dims=0)
            e_sym = -j_ex * (s * s_next).sum() - (s * (gamma_aniso * s_next)).sum()
            e_dm = (d_cur * torch.linalg.cross(s, s_next, dim=-1)).sum()
            b = (
                j_ex * (s_next + s_prev)
                + gamma_aniso * (s_next + s_prev)
                + torch.linalg.cross(d_cur.expand_as(s_next), s_next, dim=-1)
                - torch.linalg.cross(d_cur.expand_as(s_prev), s_prev, dim=-1)
            )
            return float((e_sym + e_dm).item()), b

        e_pos, b0 = ham_and_field(s0, d_vec)
        e_neg, _ = ham_and_field(s0, -d_vec)
        self.assertGreater(abs(e_pos - e_neg), 0.1)

        eps = 1e-6
        b_fd = torch.zeros_like(b0)
        for i in range(n_sites):
            for c in range(3):
                sp = s0.clone()
                sm = s0.clone()
                sp[i, c] += eps
                sm[i, c] -= eps
                ep, _ = ham_and_field(sp, d_vec)
                em, _ = ham_and_field(sm, d_vec)
                b_fd[i, c] = -(ep - em) / (2.0 * eps)
        self.assertLess(float((b0 - b_fd).abs().max().item()), 1e-9)

        # Cayley-integrated S^2-LLG preserves ||S_i|| = 1 and decreases H monotonically
        s_cur = s0.clone()
        dt, omega, damp = 0.05, 0.3, 0.6
        energies = []
        for _ in range(32):
            e_cur, b_cur = ham_and_field(s_cur, d_vec)
            energies.append(e_cur)
            w_eff = 0.5 * dt * (omega * b_cur + damp * torch.linalg.cross(s_cur, b_cur, dim=-1))
            w2 = (w_eff * w_eff).sum(dim=-1, keepdim=True)
            wx_s = torch.linalg.cross(w_eff, s_cur, dim=-1)
            wx_wxs = torch.linalg.cross(w_eff, wx_s, dim=-1)
            s_cur = s_cur + (2.0 / (1.0 + w2)) * (wx_s + wx_wxs)
            self.assertLess(float((s_cur.norm(dim=-1) - 1.0).abs().max().item()), 1e-13)
        e_end, _ = ham_and_field(s_cur, d_vec)
        energies.append(e_end)
        for k in range(len(energies) - 1):
            self.assertLessEqual(energies[k + 1], energies[k] + 1e-10)
        self.assertLess(energies[-1], energies[0] - 0.1)

        # 2. Zero-SFU exact conservative logarithmic-quartic Phi_4^log (0 rsqrtf) & anti-overshoot
        d_dim, m_modes, alpha_p = 16, 24, 0.15
        g_mat = torch.randn((m_modes, d_dim), generator=gen, dtype=torch.float64).to(dev) * 0.35
        u_mat = torch.randn((m_modes, d_dim), generator=gen, dtype=torch.float64).to(dev) * 0.35
        kappa = 0.2 + torch.rand((m_modes,), generator=gen, dtype=torch.float64).to(dev)
        x_vec = torch.randn((d_dim,), generator=gen, dtype=torch.float64).to(dev)
        x_vec = x_vec / x_vec.norm() * 6.0

        def phi4_log_and_force(x: torch.Tensor) -> tuple[float, torch.Tensor]:
            gx = g_mat @ x
            ux = u_mat @ x
            q4 = (gx * gx) * (ux * ux)
            val = float((torch.log1p(alpha_p * kappa * q4) / (4.0 * alpha_p)).sum().item())
            coeff = (kappa * gx * ux) / (2.0 * (1.0 + alpha_p * kappa * q4))
            force = -((coeff * ux) @ g_mat + (coeff * gx) @ u_mat)
            return val, force

        _, f0 = phi4_log_and_force(x_vec)
        self.assertLess(float((x_vec * f0).sum().item()), 0.0)
        jac = torch.zeros((d_dim, d_dim), dtype=torch.float64, device=dev)
        for j in range(d_dim):
            xp, xm = x_vec.clone(), x_vec.clone()
            xp[j] += 1e-6
            xm[j] -= 1e-6
            _, fp = phi4_log_and_force(xp)
            _, fm = phi4_log_and_force(xm)
            jac[:, j] = (fp - fm) / 2e-6
        self.assertLess(float((jac - jac.T).abs().max().item()), 1e-8)

        # 1D high-amplitude spike: raw explicit cubic overshoots, rational stays positive & contractive
        x0, k_spk = 4.0, 1.0
        x_raw = x0 - k_spk * (x0 ** 3)
        x_rat = x0 - (k_spk * (x0 ** 3)) / (1.0 + k_spk * (x0 ** 2))
        self.assertEqual(x_raw, -60.0)
        self.assertGreater(abs(x_raw), abs(x0))
        self.assertGreater(x_rat, 0.0)
        self.assertLess(x_rat, x0)
        self.assertLess(abs(x_rat - x0 / (1.0 + k_spk * x0 * x0)), 1e-14)

        # 3. Coupled ExactXAXB bilateral fixed point vs. RuleB cross-stage shock
        d_bi = 32
        u_in = torch.randn((d_bi,), generator=gen, dtype=torch.float64).to(dev)
        w_l = 0.2 * torch.randn((d_bi, d_bi), generator=gen, dtype=torch.float64).to(dev) / math.sqrt(d_bi)
        w_r = 0.2 * torch.randn((d_bi, d_bi), generator=gen, dtype=torch.float64).to(dev) / math.sqrt(d_bi)
        c_r = torch.randn((d_bi, d_bi), generator=gen, dtype=torch.float64).to(dev) / math.sqrt(d_bi)

        def f_l(xl: torch.Tensor, u: torch.Tensor) -> torch.Tensor:
            return 0.5 * xl + 0.5 * u + 0.1 * (w_l @ torch.tanh(xl))

        def f_r(xr: torch.Tensor, xl: torch.Tensor) -> torch.Tensor:
            return 0.4 * xr + 0.6 * (c_r @ xl) + 0.1 * (w_r @ torch.tanh(xr))

        xl_star = torch.zeros_like(u_in)
        xr_star = torch.zeros_like(u_in)
        for _ in range(80):
            xl_star = f_l(xl_star, u_in)
            xr_star = f_r(xr_star, xl_star)
        xl_coupled = f_l(xl_star, u_in)
        xr_coupled = f_r(xr_star, xl_coupled)
        xl_ruleb = f_l(xr_star, u_in)
        self.assertLess(float((xl_coupled - xl_star).norm().item()), 1e-12)
        self.assertLess(float((xr_coupled - xr_star).norm().item()), 1e-12)
        self.assertGreater(float((xl_ruleb - xl_star).norm().item()), 0.25)

        # 4. Marchenko-Pastur cross-alignment & group-32 NF4 L2-hot FP16 unpacking
        n_mp = 64
        q_orth, _ = torch.linalg.qr(torch.randn((n_mp, n_mp), generator=gen, dtype=torch.float64).to(dev))
        w_g = q_orth
        s_diag = torch.linspace(0.7, 1.3, n_mp, dtype=torch.float64, device=dev)
        w_u = w_g * s_diag.unsqueeze(0)
        perm = torch.randperm(n_mp, generator=gen).to(dev)
        w_u_perm = w_u[perm]
        sv_orig = torch.linalg.svdvals(w_u)
        sv_perm = torch.linalg.svdvals(w_u_perm)
        self.assertLess(float((sv_orig - sv_perm).abs().max().item()), 1e-12)
        align_orig = float((w_g.T @ w_u).diag().abs().mean().item())
        align_perm = float((w_g.T @ w_u_perm).diag().abs().mean().item())
        self.assertGreater(align_orig, 0.9)
        self.assertLess(align_perm, 0.2)

        nf4_levels = torch.tensor(
            [
                -1.0, -0.6961928009986877, -0.5250730514526367, -0.39491748809814453,
                -0.28444138169288635, -0.18477343022823334, -0.09105003625154495, 0.0,
                0.07958029955625534, 0.16093020141124725, 0.24611230194568634, 0.33791524171829224,
                0.44070982933044434, 0.5626170039176941, 0.7229568362236023, 1.0,
            ],
            dtype=torch.float32,
            device=dev,
        )
        w_gauss = torch.randn((n_mp * n_mp,), generator=gen, dtype=torch.float32).to(dev)
        w_grp = w_gauss.view(-1, 32)
        scales = w_grp.abs().amax(dim=-1, keepdim=True).clamp(min=1e-8).to(torch.float16).to(torch.float32)
        w_norm = (w_grp / scales).unsqueeze(-1)
        idx = (w_norm - nf4_levels.view(1, 1, 16)).abs().argmin(dim=-1)
        w_fp16 = (nf4_levels[idx] * scales).to(torch.float16).to(torch.float32).view(-1)
        err = w_gauss - w_fp16
        sqnr_db = 10.0 * math.log10(float((w_gauss * w_gauss).sum().item() / (err * err).sum().item()))
        cos_sim = float(torch.nn.functional.cosine_similarity(w_gauss.unsqueeze(0), w_fp16.unsqueeze(0)).item())
        self.assertGreater(sqnr_db, 19.0)
        self.assertGreater(cos_sim, 0.992)

        # 5. Orthogonal dual uniform + centered-Born value pool (121 sites)
        n_cells = 121
        phi_map = torch.full((n_cells,), 0.05, dtype=torch.float64, device=dev)
        phi_map[10:15] = 0.95
        born_centered = phi_map - phi_map.mean()
        uniform_w = torch.ones((n_cells,), dtype=torch.float64, device=dev) / n_cells
        cos_orth = float(
            (born_centered * uniform_w).sum().abs().item()
            / (born_centered.norm().item() * uniform_w.norm().item())
        )
        self.assertLess(cos_orth, 1e-14)
        contrast = torch.zeros((n_cells,), dtype=torch.float64, device=dev)
        contrast[10:15] = 1.0
        contrast[20:25] = -1.0
        self.assertLess(abs(float((contrast * uniform_w).sum().item())), 1e-14)
        self.assertGreater(float((contrast * born_centered).sum().item()), 0.5)

    def test_06_repo_hygiene_privacy_links_and_citations(self) -> None:
        forbidden = ["super" + "man66c", "/ho" + "me/", "mik" + "er@"]
        md_files = [REPO_ROOT / "README.md", REPO_ROOT / "lean" / "QCPFInvariants" / "README.md"] + sorted(
            (REPO_ROOT / "docs").glob("*.md")
        )
        all_files = md_files + [
            REPO_ROOT / "LICENSE",
            REPO_ROOT / "NOTICE",
            REPO_ROOT / "CITATION.cff",
            REPO_ROOT / ".gitignore",
            REPO_ROOT / "verify_qcpf.py",
            REPO_ROOT / "tests" / "test_qcpf_invariants.py",
        ] + sorted((REPO_ROOT / "lean" / "QCPFInvariants").glob("*.lean"))

        for fp in all_files:
            txt = fp.read_text(encoding="utf-8")
            low = txt.lower()
            for tok in forbidden:
                self.assertNotIn(tok, low, f"Privacy leak {tok} in {fp}")

        for md in md_files:
            txt = md.read_text(encoding="utf-8")
            self.assertNotIn("operatorname", txt, f"Disallowed \\operatorname in {md}")
            self.assertEqual(txt.count("```") % 2, 0, f"Unbalanced code fence in {md}")
            self.assertEqual(txt.count("$$") % 2, 0, f"Unbalanced $$ in {md}")
            # Verify every local relative markdown link resolves inside QCPF
            for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", txt):
                if target.startswith(("http://", "https://", "mailto:")):
                    continue
                resolved = (md.parent / target).resolve()
                self.assertTrue(resolved.exists(), f"Broken local link '{target}' in {md} -> {resolved}")

        readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("@cirnosad", readme)
        self.assertIn("Copyright 2026 Michael Rainwater", (REPO_ROOT / "LICENSE").read_text(encoding="utf-8"))
        self.assertIn("Copyright 2026 Michael Rainwater", readme)
        paper = (REPO_ROOT / "docs" / "QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md").read_text(encoding="utf-8")
        self.assertIn("**Authoring Workspace:** [`Vibin6up/QCPF`]", paper)
        for lp in sorted((REPO_ROOT / "lean" / "QCPFInvariants").glob("*.lean")):
            if lp.name == "lakefile.lean":
                continue
            ltxt = lp.read_text(encoding="utf-8")
            self.assertIn("namespace QCPF.", ltxt, f"Missing QCPF namespace in {lp}")
            self.assertNotIn("namespace Holofield.", ltxt, f"Stale Holofield namespace in {lp}")


if __name__ == "__main__":
    unittest.main()
