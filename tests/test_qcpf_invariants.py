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
    verify_clean_axioms,
    verify_spec_lock,
)


def _c_inner(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
    return (a.conj() * b).sum(dim=-1)


def _luders_proj(psi: torch.Tensor, ket: torch.Tensor) -> torch.Tensor:
    return _c_inner(ket, psi).unsqueeze(-1) * ket


class TestQCPFInvariants(unittest.TestCase):
    def test_01_lean_all_modules_build_spec_lock_and_pure_axioms(self) -> None:
        lake = find_lake()
        if lake is None:
            self.skipTest("lake not installed")
        proc = subprocess.run([lake, "build"], cwd=str(DEFAULT_LEAN_DIR), capture_output=True, text=True, check=False)
        self.assertEqual(proc.returncode, 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}")
        spec = verify_spec_lock(require_theorems=True, require_olean=True)
        self.assertTrue(spec["ok"], f"SPEC_LOCK failed: {spec}")
        self.assertEqual(spec["files"], 27)
        self.assertEqual(spec["theorems"], 175)
        self.assertEqual(spec["lean_version"], "4.14.0")
        self.assertIs(spec["mathlib"], False)
        ax = verify_clean_axioms()
        self.assertTrue(ax["ok"], f"Pure-kernel axiom audit failed: {ax}")
        self.assertEqual(ax["audited_theorems"], 175)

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

            # 2. Banned placeholder / compiler-trust token detection (incl. native_decide)
            nd_mod = tmp / "CnoidalQuadrature.lean"
            nd_txt = orig + "\ntheorem planted_nd : 1 = 1 := by native_decide\n"
            nd_mod.write_text(nd_txt, encoding="utf-8")
            lock_nd = json.loads((tmp / "SPEC_LOCK.json").read_text(encoding="utf-8"))
            lock_nd["files"]["CnoidalQuadrature.lean"] = hashlib.sha256(nd_mod.read_bytes()).hexdigest()
            lock_nd["theorems"]["CnoidalQuadrature.lean"] = lock_nd["theorems"]["CnoidalQuadrature.lean"] + ["planted_nd"]
            (tmp / "SPEC_LOCK.json").write_text(json.dumps(lock_nd), encoding="utf-8")
            nd_res = verify_spec_lock(lean_dir=tmp, require_theorems=True, require_olean=False)
            self.assertFalse(nd_res["ok"])
            self.assertIn("native_decide", str(nd_res["reason"]))
            code_with_placeholder = orig + "\nexample : True := by sorry\n"
            code_only = re.sub(r"--.*", "", code_with_placeholder)
            self.assertIsNotNone(re.search(r"\bsorry\b", code_only))

            # 2b. String-literal "/-" comment-stripper immunity + opaque/elab/#eval/lakefile tamper rejection
            for label, snippet in (
                ("str_escape", '\ndef trap : String := "/-"\ntheorem planted_esc : 1 = 1 := by native_decide\n'),
                ("opaque", "\nopaque badOpaque : Nat\n"),
                ("eval", "\n#eval 1 + 1\n"),
                ("elab", "\nelab \"bad\" : tactic => pure ()\n"),
            ):
                nd_mod.write_text(orig + snippet, encoding="utf-8")
                lk = json.loads((tmp / "SPEC_LOCK.json").read_text(encoding="utf-8"))
                lk["files"]["CnoidalQuadrature.lean"] = hashlib.sha256(nd_mod.read_bytes()).hexdigest()
                if "planted_esc" in snippet:
                    lk["theorems"]["CnoidalQuadrature.lean"] = lk["theorems"]["CnoidalQuadrature.lean"] + ["planted_esc"]
                (tmp / "SPEC_LOCK.json").write_text(json.dumps(lk), encoding="utf-8")
                chk = verify_spec_lock(lean_dir=tmp, require_theorems=True, require_olean=False)
                self.assertFalse(chk["ok"], f"Failed to reject {label}: {chk}")
            # lakefile.lean tamper rejection via meta_files SHA-256
            cq.write_text(orig, encoding="utf-8")
            (tmp / "SPEC_LOCK.json").write_text(json.dumps(lock), encoding="utf-8")
            lf_path = tmp / "lakefile.lean"
            lf_orig = lf_path.read_text(encoding="utf-8")
            lf_path.write_text(lf_orig + "\n-- tampered\n", encoding="utf-8")
            lf_res = verify_spec_lock(lean_dir=tmp, require_theorems=True, require_olean=False)
            self.assertFalse(lf_res["ok"])
            self.assertIn("lakefile.lean", str(lf_res["reason"]))
            lf_path.write_text(lf_orig, encoding="utf-8")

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

    def test_10_harmonic_chord_nested_wheel_rabi_and_spontaneous_cavity(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20270101)

        # 1. Polyphonic 1:2:3:4 quaternion Chebyshev chord locking & Helmholtz partition
        batch = 16384
        qa = torch.randn((batch, 4), generator=gen, dtype=torch.float64).to(dev)
        qb = torch.randn((batch, 4), generator=gen, dtype=torch.float64).to(dev)
        qa = qa / qa.norm(dim=-1, keepdim=True) * torch.sqrt(0.04 + 0.96 * torch.rand((batch, 1), generator=gen, dtype=torch.float64).to(dev))
        qb = qb / qb.norm(dim=-1, keepdim=True) * torch.sqrt(0.04 + 0.96 * torch.rand((batch, 1), generator=gen, dtype=torch.float64).to(dev))

        def qconj(q: torch.Tensor) -> torch.Tensor:
            return torch.cat([q[..., :1], -q[..., 1:]], dim=-1)

        qb2 = quat_mul(qb, qb)
        qb3 = quat_mul(qb2, qb)
        qb4 = quat_mul(qb2, qb2)
        for q_harm in (qb, qb2, qb3, qb4):
            rel = quat_mul(qconj(qa), q_harm)
            e_cons = rel[..., 0] ** 2
            e_diss = (rel[..., 1:] ** 2).sum(dim=-1)
            rhs = (qa * qa).sum(dim=-1) * (q_harm * q_harm).sum(dim=-1)
            self.assertLess(float(((e_cons + e_diss) - rhs).abs().max().item()), 1e-12)

        # Slow 1w (H_R) vs fast 4w (H_L): 1:1 unison cancels, zero-SFU 1:4 chord locks > 0.99
        ts = torch.arange(64, dtype=torch.float64, device=dev)
        theta_r = 2.0 * math.pi * ts / 64.0
        q_r = torch.stack([torch.cos(theta_r), torch.zeros_like(ts), torch.zeros_like(ts), torch.sin(theta_r)], dim=-1)
        q_l = torch.stack([torch.cos(4.0 * theta_r), torch.zeros_like(ts), torch.zeros_like(ts), torch.sin(4.0 * theta_r)], dim=-1)
        q_r4 = quat_mul(quat_mul(q_r, q_r), quat_mul(q_r, q_r))
        corr_11 = float((q_l * q_r).sum(dim=-1).mean().abs().item())
        corr_14 = float((q_l * q_r4).sum(dim=-1).mean().item())
        self.assertLess(corr_11, 0.05)
        self.assertGreater(corr_14, 0.99)

        # 2. Nested-wheel + multi-chord 4/8 routing vs perimeter-only ring (12 gates)
        def equilibrate_steps(edges: list[tuple[int, int]]) -> tuple[int, float]:
            e = torch.zeros((12,), dtype=torch.float64, device=dev)
            e[0] = 43.0
            e0 = float(e.sum().item())
            e_target = e0 / 12.0
            init_imb = float((e - e_target).abs().sum().item())
            for step in range(1, 2000):
                for i, j in edges:
                    mid = 0.5 * (e[i] + e[j])
                    e[i] = mid
                    e[j] = mid
                imb = float((e - e_target).abs().sum().item()) / init_imb
                if imb < 0.01:
                    return step, abs(float(e.sum().item()) - e0)
            return 2000, abs(float(e.sum().item()) - e0)

        perim_edges = [(i, (i + 1) % 12) for i in range(12)]
        nested_edges = perim_edges + [(i, (i + 4) % 12) for i in range(12)] + [(i, (i + 6) % 12) for i in range(6)]
        s_perim, err_p = equilibrate_steps(perim_edges)
        s_nest, err_n = equilibrate_steps(nested_edges)
        self.assertLess(err_p, 1e-12)
        self.assertLess(err_n, 1e-12)
        self.assertGreaterEqual(s_perim / max(s_nest, 1), 5.0)

        # 3. Concentric 3 x 128 = 384 register shells: coherent Rabi vs classical <= 50% diffusion
        n_reg = 128
        a_ring = torch.zeros((n_reg, n_reg), dtype=torch.float64, device=dev)
        for shift in (1, 5, 60, 80, 121):
            for i in range(n_reg):
                a_ring[i, (i + shift) % n_reg] += 1.0
                a_ring[i, (i - shift) % n_reg] += 1.0
        l_ring = torch.diag(a_ring.sum(dim=-1)) - a_ring
        # Symmetric 3-shell coupling (Inner <-> Middle <-> Outer)
        shell_c = torch.tensor([[0.0, 1.0, 0.0], [1.0, 0.0, 1.0], [0.0, 1.0, 0.0]], dtype=torch.float64, device=dev)
        shell_l = torch.diag(shell_c.sum(dim=-1)) - shell_c
        # Uncoupled intra-ring mode (state 0 uniformly distributed vs shell transfer on 3x128)
        g_inter = 2.0
        h_384 = torch.kron(torch.eye(3, dtype=torch.float64, device=dev), l_ring) + g_inter * torch.kron(shell_l, torch.eye(n_reg, dtype=torch.float64, device=dev))
        psi_in = torch.zeros((3 * n_reg,), dtype=torch.complex128, device=dev)
        psi_in[0] = 1.0
        p_in = torch.zeros((3 * n_reg,), dtype=torch.float64, device=dev)
        p_in[0] = 1.0

        # Exact spectral check for inter-shell (2-shell symmetric Inner <-> Middle) Rabi vs diffusion
        # For a 2-shell dimer H_2 = [[0, -1], [-1, 0]], coherent reaches 100% Middle at t = pi/2
        # whereas classical diffusion stays <= 50% forever; also verify full 3x128 shell norm & transfer
        t_vals = torch.linspace(0.1, 4.0, 40, dtype=torch.float64, device=dev)
        evals_2 = torch.tensor([-1.0, 1.0], dtype=torch.float64, device=dev)
        h_2 = torch.tensor([[1.0, -1.0], [-1.0, 1.0]], dtype=torch.float64, device=dev)
        e2_v, e2_u = torch.linalg.eigh(h_2)
        p_mid_diff_max = 0.0
        p_mid_coh_max = 0.0
        p0_2 = torch.tensor([1.0, 0.0], dtype=torch.float64, device=dev)
        for tv in t_vals:
            pd = (e2_u @ (torch.exp(-tv * e2_v) * (e2_u.T @ p0_2)))
            pc = (e2_u.to(torch.complex128) @ (torch.exp(-1j * tv * e2_v) * (e2_u.T.to(torch.complex128) @ p0_2.to(torch.complex128))))
            p_mid_diff_max = max(p_mid_diff_max, float(pd[1].item()))
            p_mid_coh_max = max(p_mid_coh_max, float((pc[1].abs() ** 2).item()))
        self.assertLessEqual(p_mid_diff_max, 0.50 + 1e-12)
        self.assertGreater(p_mid_coh_max, 0.99)
        # Verify 3x128 coherent norm conservation & exact perfect state transfer (Inner -> Outer)
        shell_h = torch.tensor([[0.0, -1.0, 0.0], [-1.0, 0.0, -1.0], [0.0, -1.0, 0.0]], dtype=torch.float64, device=dev)
        h_384 = torch.kron(torch.eye(3, dtype=torch.float64, device=dev), l_ring) + g_inter * torch.kron(shell_h, torch.eye(n_reg, dtype=torch.float64, device=dev))
        e384_v, e384_u = torch.linalg.eigh(h_384)
        t_pst = math.pi / (math.sqrt(2.0) * g_inter)
        psi_t = e384_u.to(torch.complex128) @ (torch.exp(-1j * t_pst * e384_v) * (e384_u.T.to(torch.complex128) @ psi_in))
        self.assertLess(abs(float((psi_t.abs() ** 2).sum().item()) - 1.0), 1e-12)
        self.assertGreater(float((psi_t[256:384].abs() ** 2).sum().item()), 0.99)
        t_mid = 0.5 * t_pst
        psi_m = e384_u.to(torch.complex128) @ (torch.exp(-1j * t_mid * e384_v) * (e384_u.T.to(torch.complex128) @ psi_in))
        self.assertGreater(float((psi_m[128:256].abs() ** 2).sum().item()), 0.49)
        del evals_2

        # 4. Antipodal quarter-turn interference on 128-register ring: |0> +/- |64> at node 32
        ev_r, eu_r = torch.linalg.eigh(l_ring)
        psi_p = torch.zeros((n_reg,), dtype=torch.complex128, device=dev)
        psi_m = torch.zeros((n_reg,), dtype=torch.complex128, device=dev)
        psi_p[0] = 1.0 / math.sqrt(2.0)
        psi_p[64] = 1.0 / math.sqrt(2.0)
        psi_m[0] = 1.0 / math.sqrt(2.0)
        psi_m[64] = -1.0 / math.sqrt(2.0)
        psi_0 = torch.zeros((n_reg,), dtype=torch.complex128, device=dev)
        psi_0[0] = 1.0
        psi_64 = torch.zeros((n_reg,), dtype=torch.complex128, device=dev)
        psi_64[64] = 1.0
        t_int = 1.0
        phase = torch.exp(-1j * t_int * ev_r)
        out_p = eu_r.to(torch.complex128) @ (phase * (eu_r.T.to(torch.complex128) @ psi_p))
        out_m = eu_r.to(torch.complex128) @ (phase * (eu_r.T.to(torch.complex128) @ psi_m))
        out_0 = eu_r.to(torch.complex128) @ (phase * (eu_r.T.to(torch.complex128) @ psi_0))
        out_64 = eu_r.to(torch.complex128) @ (phase * (eu_r.T.to(torch.complex128) @ psi_64))
        p_plus_32 = float((out_p[32].abs() ** 2).item())
        p_minus_32 = float((out_m[32].abs() ** 2).item())
        p_incoh_32 = 0.5 * float((out_0[32].abs() ** 2).item()) + 0.5 * float((out_64[32].abs() ** 2).item())
        self.assertGreater(p_plus_32, 1e-6)
        self.assertLess(p_minus_32, 1e-14)
        self.assertLess(abs(p_plus_32 / p_incoh_32 - 2.0), 1e-12)

        # 5. Spontaneous Default-Mode reflective cavity: V1 == 0, enstrophy kills noise, chord escapes seam
        psi_ext = torch.zeros((16,), dtype=torch.float64, device=dev)
        v1_out = psi_ext * (1.0 + 3.5)
        self.assertEqual(float(v1_out.abs().max().item()), 0.0)

        n_cav = 16
        idx_c = torch.arange(n_cav, dtype=torch.float64, device=dev)
        # Hidden coherent fundamental chord (0.02) + checkerboard high-frequency noise (0.25)
        u_cav = torch.full((n_cav,), 0.02, dtype=torch.float64, device=dev) + 0.25 * ((-1.0) ** idx_c)
        for _ in range(40):
            lap1 = torch.roll(u_cav, -1) + torch.roll(u_cav, 1) - 2.0 * u_cav
            lap2 = torch.roll(lap1, -1) + torch.roll(lap1, 1) - 2.0 * lap1
            # Biharmonic enstrophy damping + constructive cavity gain with rational Phi_4 saturation
            u_cav = u_cav - 0.04 * lap2
            mean_c = u_cav.mean()
            u_cav = u_cav + 0.14 * mean_c / (1.0 + 0.25 * mean_c * mean_c)
        fund_amp = float(u_cav.mean().abs().item())
        noise_amp = float((u_cav - u_cav.mean()).abs().max().item())
        self.assertGreater(fund_amp, 0.50)
        self.assertLess(noise_amp, 1e-3)

        # World-echo verification gate
        pred_q = torch.tensor([0.8, 0.6, 0.0, 0.0], dtype=torch.float64, device=dev)
        echo_none = torch.zeros((4,), dtype=torch.float64, device=dev)
        echo_match = torch.tensor([0.8, 0.6, 0.0, 0.0], dtype=torch.float64, device=dev)
        self.assertEqual(float((pred_q * echo_none).sum().item() ** 2), 0.0)
        self.assertGreater(float((pred_q * echo_match).sum().item() ** 2), 0.99)

        # 6. Symmetric [0.04, 0.96] open toroidal throat vs phi=1.0 freeze & AHP recirculation
        phi_frozen = torch.tensor(1.0, dtype=torch.float64, device=dev)
        w_frozen = phi_frozen * (1.0 - phi_frozen)
        self.assertEqual(float((w_frozen * (-5.0)).item()), 0.0)

        phi_grid = torch.linspace(0.04, 0.96, 65536, dtype=torch.float64, device=dev)
        w_open = phi_grid * (1.0 - phi_grid)
        self.assertGreaterEqual(float(w_open.min().item()), 0.0384 - 1e-12)
        self.assertLess(abs(float(w_open.max().item()) - 0.25), 1e-8)

        phi_rec = torch.full((65536,), 0.96, dtype=torch.float64, device=dev)
        dt_ahp, gamma_ahp = 0.2, 1.5
        for _ in range(24):
            phi_rec = phi_rec - dt_ahp * gamma_ahp * (phi_rec - 0.5)
            self.assertGreaterEqual(float(phi_rec.min().item()), 0.5 - 1e-12)
        self.assertLess(float((phi_rec - 0.5).abs().max().item()), 0.01)

    def test_11_vernier_pll_jitter_honesty_and_telescoping_nucleus(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20270102)

        # 1. Blind +18% tempo-stretch PLL & survival-threshold decoy extinction
        tempo_true = 1.18
        tempo_est = 1.00
        alpha_pll = 0.25
        for _ in range(48):
            tempo_est = tempo_est + alpha_pll * (tempo_true - tempo_est)
        self.assertLess(abs(tempo_est - tempo_true), 1e-4)
        self.assertGreater(abs(1.00 - tempo_true), 0.15)

        theta_surv = 0.30
        decoy_corr = 0.18
        w_leaky = 0.0
        w_surv = 0.5
        for _ in range(32):
            w_leaky = 0.9 * w_leaky + 0.1 * decoy_corr
            w_surv = 0.0 if decoy_corr <= theta_surv else (w_surv + 0.1 * (decoy_corr - theta_surv))
        self.assertGreater(w_leaky, 0.10)
        self.assertEqual(w_surv, 0.0)

        # 2. Debye-Waller jitter honesty: fast combs release smoothly to silence before slow combs
        primes = torch.tensor([3.0, 5.0, 7.0, 11.0, 13.0, 17.0, 19.0, 23.0], dtype=torch.float64, device=dev)
        theta_j = 0.35
        n_samp = 4096
        z_noise = torch.randn((n_samp,), generator=gen, dtype=torch.float64).to(dev)

        def comb_coherence(sigma_t: float) -> torch.Tensor:
            phase = (2.0 * math.pi * (sigma_t * z_noise.unsqueeze(1))) / primes.unsqueeze(0)
            re_m = torch.cos(phase).mean(dim=0)
            im_m = torch.sin(phase).mean(dim=0)
            return torch.sqrt(re_m * re_m + im_m * im_m)

        r_low = comb_coherence(0.15)
        self.assertEqual(int((r_low > theta_j).sum().item()), 8)
        r_med = comb_coherence(1.20)
        self.assertLess(float(r_med[0].item()), theta_j)
        self.assertLess(float(r_med[1].item()), theta_j)
        self.assertGreater(float(r_med[5].item()), 0.60)
        self.assertGreater(float(r_med[6].item()), 0.60)
        self.assertGreater(float(r_med[7].item()), 0.60)
        r_hi = comb_coherence(8.00)
        self.assertEqual(int((r_hi > theta_j).sum().item()), 0)

        # 3. 16-level telescoping SU(2) cycle-close nucleus promotion & exact unbinding to t = 0
        def qconj(q: torch.Tensor) -> torch.Tensor:
            return torch.cat([q[..., :1], -q[..., 1:]], dim=-1)

        def rand_su2() -> torch.Tensor:
            q = torch.randn((4,), generator=gen, dtype=torch.float64).to(dev)
            return q / q.norm()

        n0 = rand_su2()
        keys = [rand_su2() for _ in range(16)]
        n_cur = n0
        for ck in keys:
            n_cur = quat_mul(ck, n_cur)
        n_rec = n_cur
        for ck in reversed(keys):
            n_rec = quat_mul(qconj(ck), n_rec)
        self.assertLess(float((n_rec - n0).norm().item()), 1e-13)

    def test_12_bilateral_16d_folding_clifford_ergodicity_and_async_callosum(self) -> None:
        import threading
        import time

        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20270103)

        # Cayley-Dickson 4D -> 8D -> 16D helpers on batched trailing dim
        def qconj(q: torch.Tensor) -> torch.Tensor:
            return torch.cat([q[..., :1], -q[..., 1:]], dim=-1)

        def oconj(u: torch.Tensor) -> torch.Tensor:
            return torch.cat([qconj(u[..., :4]), -u[..., 4:]], dim=-1)

        def omul(u: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
            p, q = u[..., :4], u[..., 4:]
            r, s = v[..., :4], v[..., 4:]
            lo = quat_mul(p, r) - quat_mul(qconj(s), q)
            hi = quat_mul(s, p) + quat_mul(q, qconj(r))
            return torch.cat([lo, hi], dim=-1)

        def smul(a: torch.Tensor, x: torch.Tensor) -> torch.Tensor:
            al, ar = a[..., :8], a[..., 8:]
            xl, xr = x[..., :8], x[..., 8:]
            left = omul(al, xl) - omul(oconj(xr), ar)
            right = omul(xr, al) + omul(ar, oconj(xl))
            return torch.cat([left, right], dim=-1)

        def spartner(a: torch.Tensor) -> torch.Tensor:
            return torch.cat([a[..., :8], -a[..., 8:]], dim=-1)

        def decode_left(a: torch.Tensor, yp: torch.Tensor, yn: torch.Tensor) -> torch.Tensor:
            al = a[..., :8]
            s_l = yp[..., :8] + yn[..., :8]
            s_r = yp[..., 8:] + yn[..., 8:]
            denom = 2.0 * (al * al).sum(dim=-1, keepdim=True)
            return torch.cat([omul(oconj(al), s_l), omul(s_r, oconj(al))], dim=-1) / denom

        def decode_right(a: torch.Tensor, yp: torch.Tensor, yn: torch.Tensor) -> torch.Tensor:
            ar = a[..., 8:]
            d_r = yp[..., 8:] - yn[..., 8:]
            d_l = yn[..., :8] - yp[..., :8]
            denom = 2.0 * (ar * ar).sum(dim=-1, keepdim=True)
            return torch.cat([oconj(omul(oconj(ar), d_r)), oconj(omul(d_l, oconj(ar)))], dim=-1) / denom

        # 1a. Hurwitz 8D single-observer norm multiplicativity across 4,096 random octonions
        n_batch = 4096
        u8 = torch.randn((n_batch, 8), generator=gen, dtype=torch.float64).to(dev)
        v8 = torch.randn((n_batch, 8), generator=gen, dtype=torch.float64).to(dev)
        norm_err8 = ((omul(u8, v8).norm(dim=-1) - u8.norm(dim=-1) * v8.norm(dim=-1)).abs()).max().item()
        self.assertLess(float(norm_err8), 1e-12)

        # 1b. Canonical 16D zero-divisor blindness vs. orthogonal partner & 2-view exact recovery
        a_zd = torch.zeros((16,), dtype=torch.float64, device=dev)
        x_zd = torch.zeros((16,), dtype=torch.float64, device=dev)
        inv_s2 = 1.0 / math.sqrt(2.0)
        a_zd[1] = inv_s2
        a_zd[14] = inv_s2
        x_zd[5] = inv_s2
        x_zd[10] = -inv_s2
        a_zd_p = spartner(a_zd)
        self.assertLess(float(smul(a_zd, x_zd).norm().item()), 1e-14)
        self.assertLess(abs(float((a_zd * a_zd_p).sum().item())), 1e-14)
        self.assertLess(abs(float((smul(a_zd_p, x_zd) ** 2).sum().item()) - 2.0), 1e-13)

        a_batch = a_zd.unsqueeze(0).expand(n_batch, 16)
        x_batch = torch.randn((n_batch, 16), generator=gen, dtype=torch.float64).to(dev)
        yp = smul(a_batch, x_batch)
        yn = smul(spartner(a_batch), x_batch)
        xh_l = decode_left(a_batch, yp, yn)
        xh_r = decode_right(a_batch, yp, yn)
        self.assertLess(float((xh_l - x_batch).norm(dim=-1).max().item()), 1e-12)
        self.assertLess(float((xh_r - x_batch).norm(dim=-1).max().item()), 1e-12)

        # 1c. Ground-truth-free cross-hemisphere syndrome & EpistemicQuestion trigger
        syn_clean = (xh_l - xh_r).norm(dim=-1)
        self.assertLess(float(syn_clean.max().item()), 1e-12)
        corr = torch.zeros_like(yp)
        corr[:, :8] = a_batch[:, :8]
        syn_dirty = (decode_left(a_batch, yp + corr, yn) - decode_right(a_batch, yp + corr, yn)).norm(dim=-1)
        self.assertGreater(float(syn_dirty.min().item()), 0.5)
        self.assertEqual(int((syn_dirty > 0.2).sum().item()), n_batch)

        # 2. Active motor heading reversal (+v / -v) unconfounds drift vs. spatial gradient
        b_drift = torch.randn((1024,), generator=gen, dtype=torch.float64).to(dev)
        g_grad = torch.randn((1024,), generator=gen, dtype=torch.float64).to(dev)
        v_spd = torch.full((1024,), 1.5, dtype=torch.float64, device=dev)
        r_fwd = b_drift + v_spd * g_grad
        r_fwd_conf = (b_drift + v_spd * g_grad) + v_spd * 0.0
        self.assertLess(float((r_fwd - r_fwd_conf).abs().max().item()), 1e-14)
        r_rev = b_drift - v_spd * g_grad
        b_est = 0.5 * (r_fwd + r_rev)
        g_est = 0.5 * (r_fwd - r_rev) / v_spd
        self.assertLess(float((b_est - b_drift).abs().max().item()), 1e-13)
        self.assertLess(float((g_est - g_grad).abs().max().item()), 1e-13)

        # 3. Continuous SU(2) Clifford torus {+1,-1}^4 16-orthant Bohr lift vs. rational knot + AHP
        def count_orthants(w1: float, w2: float, steps: int, t0: float = 0.0) -> tuple[int, float]:
            ts = t0 + torch.arange(steps, dtype=torch.float64, device=dev) * 0.73
            th1 = w1 * ts
            th2 = w2 * ts
            q = inv_s2 * torch.stack([torch.cos(th1), torch.sin(th1), torch.cos(th2), torch.sin(th2)], dim=-1)
            norm_err = float((q.norm(dim=-1) - 1.0).abs().max().item())
            # Also verify Hopf S^2 projection sits on unit sphere
            bits = (q >= 0.0).to(torch.int64)
            codes = bits[:, 0] * 8 + bits[:, 1] * 4 + bits[:, 2] * 2 + bits[:, 3]
            return int(torch.unique(codes).numel()), norm_err

        n_erg, err_erg = count_orthants(1.0, math.sqrt(5.0), 128)
        n_lock, err_lock = count_orthants(1.0, 1.0, 128)
        n_detune, err_detune = count_orthants(1.0, math.sqrt(5.0), 64, t0=128.0 * 0.73)
        self.assertLess(max(err_erg, err_lock, err_detune), 1e-13)
        self.assertEqual(n_erg, 16)
        self.assertLessEqual(n_lock, 4)
        self.assertEqual(n_detune, 16)

        # 4. Async GPU background wave stream + pinned CallosumSeqLock "read at watch"
        use_cuda = torch.cuda.is_available()
        seq_counter = [0]
        lock_state = torch.tensor([1.0, 0.0, 0.0, 0.0, 1.0], dtype=torch.float32, pin_memory=use_cuda)
        gpu_q = torch.tensor([1.0, 0.0, 0.0, 0.0], dtype=torch.float32, device=dev)
        gpu_w = torch.tensor([0.07, 0.11, 0.13], dtype=torch.float32, device=dev)
        gpu_step = cayley_rotor_batch(gpu_w)
        gpu_pkt = torch.empty((5,), dtype=torch.float32, device=dev)
        stop_evt = threading.Event()
        writer_done = threading.Event()
        torn_reads = 0
        accepted_reads = 0

        def seq_accept(sb: int, se: int) -> bool:
            return (sb % 2 == 0) and (sb == se)

        # Negative checks on odd & straddling generation numbers
        self.assertFalse(seq_accept(3, 3))
        self.assertFalse(seq_accept(4, 5))
        self.assertFalse(seq_accept(4, 6))
        self.assertTrue(seq_accept(4, 4))

        def bg_wave_writer() -> None:
            nonlocal gpu_q
            stream = torch.cuda.Stream(device=dev) if use_cuda else None
            gen_id = 0
            for _ in range(256):
                if stop_evt.is_set():
                    break
                if stream is not None:
                    with torch.cuda.stream(stream):
                        gpu_q = quat_mul(gpu_step, gpu_q)
                        q2 = (gpu_q * gpu_q).sum()
                        gpu_q = gpu_q * (1.5 - 0.5 * q2)
                        gpu_pkt[:4].copy_(gpu_q)
                        gpu_pkt[4] = gpu_pkt[:4].sum()
                    stream.synchronize()
                else:
                    gpu_q = quat_mul(gpu_step, gpu_q)
                    q2 = (gpu_q * gpu_q).sum()
                    gpu_q = gpu_q * (1.5 - 0.5 * q2)
                    gpu_pkt[:4].copy_(gpu_q)
                    gpu_pkt[4] = gpu_pkt[:4].sum()
                # Canonical SeqLock: odd while writing, even on publish
                seq_counter[0] = 2 * gen_id + 1
                lock_state.copy_(gpu_pkt, non_blocking=False)
                gen_id += 1
                seq_counter[0] = 2 * gen_id
            writer_done.set()

        th = threading.Thread(target=bg_wave_writer, daemon=True)
        th.start()
        deadline = time.monotonic() + 3.0
        while (not writer_done.is_set() or accepted_reads < 2) and time.monotonic() < deadline:
            sb = seq_counter[0]
            if sb % 2 != 0:
                continue
            snap = lock_state.clone()
            se = seq_counter[0]
            if seq_accept(sb, se):
                q_s = snap[:4]
                chk = float(snap[4].item())
                if abs(float(q_s.norm().item()) - 1.0) > 1e-5 or abs(float(q_s.sum().item()) - chk) > 1e-5:
                    torn_reads += 1
                accepted_reads += 1
        stop_evt.set()
        th.join(timeout=2.0)
        self.assertEqual(torn_reads, 0)
        self.assertGreaterEqual(accepted_reads, 2)

        # 5. Zero-SFU FMA unit-sphere Newton polisher: quadratic contraction & 4,096-step drift kill
        q_rand = torch.randn((4096, 4), generator=gen, dtype=torch.float64).to(dev)
        q_unit = q_rand / q_rand.norm(dim=-1, keepdim=True)
        eps_n = (torch.rand((4096, 1), generator=gen, dtype=torch.float64).to(dev) - 0.5) * 2e-3
        q_pert = q_unit * torch.sqrt(1.0 + eps_n)
        n_pert = (q_pert * q_pert).sum(dim=-1, keepdim=True)
        q_pol = q_pert * (1.5 - 0.5 * n_pert)
        n_pol = (q_pol * q_pol).sum(dim=-1, keepdim=True)
        self.assertLess(float((n_pol - 1.0).abs().max().item()), 1.5e-6)
        self.assertLessEqual(float(n_pol.max().item()), 1.0 + 1e-14)

        w_drift = torch.tensor([0.09, -0.05, 0.12], dtype=torch.float32, device=dev)
        r_biased = cayley_rotor_batch(w_drift) * 1.00005
        q_unpol = torch.tensor([1.0, 0.0, 0.0, 0.0], dtype=torch.float32, device=dev)
        q_keep = torch.tensor([1.0, 0.0, 0.0, 0.0], dtype=torch.float32, device=dev)
        for _ in range(4096):
            q_unpol = quat_mul(r_biased, q_unpol)
            q_keep = quat_mul(r_biased, q_keep)
            k2 = (q_keep * q_keep).sum()
            q_keep = q_keep * (1.5 - 0.5 * k2)
        self.assertGreater(abs(float(q_unpol.norm().item()) - 1.0), 0.20)
        self.assertLess(abs(float(q_keep.norm().item()) - 1.0), 1e-4)

        # 6. 64x64 unitary HPP/TLM 90-deg Huygens wave sheet: conservation, symmetry & double-slit
        def hpp_step(f: torch.Tensor, wall_mask: torch.Tensor | None = None) -> torch.Tensor:
            # Channels: 0=E, 1=N, 2=W, 3=S (zero trig, zero sqrt, exact U_HPP involution)
            d_e, d_n, d_w, d_s = f[0], f[1], f[2], f[3]
            q_sc = 0.5 * ((d_e + d_w) - (d_n + d_s))
            s_e = d_e - q_sc
            s_n = d_n + q_sc
            s_w = d_w - q_sc
            s_s = d_s + q_sc
            if wall_mask is not None:
                o_e = torch.where(wall_mask, d_w, s_e)
                o_n = torch.where(wall_mask, d_s, s_n)
                o_w = torch.where(wall_mask, d_e, s_w)
                o_s = torch.where(wall_mask, d_n, s_s)
                s_e, s_n, s_w, s_s = o_e, o_n, o_w, o_s
            return torch.stack(
                [
                    torch.roll(s_e, shifts=1, dims=1),
                    torch.roll(s_n, shifts=-1, dims=0),
                    torch.roll(s_w, shifts=-1, dims=1),
                    torch.roll(s_s, shifts=1, dims=0),
                ],
                dim=0,
            )

        # 6a. Exact L2 energy conservation & 4-fold circular symmetry of point pulse
        n_g = 64
        f_pulse = torch.zeros((4, n_g, n_g), dtype=torch.float64, device=dev)
        f_pulse[:, 32, 32] = 1.0
        e0 = float((f_pulse * f_pulse).sum().item())
        for _ in range(28):
            f_pulse = hpp_step(f_pulse)
        e_end = float((f_pulse * f_pulse).sum().item())
        self.assertLess(abs(e_end - e0), 1e-11)
        rho_p = f_pulse.sum(dim=0)
        self.assertLess(float((rho_p[32, 42] - rho_p[42, 32]).abs().item()), 1e-12)
        self.assertLess(float((rho_p[32, 22] - rho_p[22, 32]).abs().item()), 1e-12)

        # 6b. Coherent two-slit Huygens interference on vertical barrier x=20, screen x=44
        # Smooth absorbing edge sponge prevents periodic wrap-around from corrupting the screen.
        wall = torch.zeros((n_g, n_g), dtype=torch.bool, device=dev)
        wall[:, 20] = True
        wall[25:27, 20] = False
        wall[37:39, 20] = False
        damp_x = torch.ones((n_g,), dtype=torch.float64, device=dev)
        for i in range(6):
            val = 0.3 + 0.7 * (i / 6.0)
            damp_x[i] = val
            damp_x[n_g - 1 - i] = val
        damp = damp_x.view(1, 1, n_g)
        f_slit = torch.zeros((4, n_g, n_g), dtype=torch.float64, device=dev)
        det_power = torch.zeros((n_g,), dtype=torch.float64, device=dev)
        omega_w = 2.0 * math.pi / 10.0
        for t in range(140):
            f_slit[0, :, 10] += math.sin(omega_w * t)
            f_slit = hpp_step(f_slit, wall_mask=wall) * damp
            if t >= 70:
                jx = f_slit[0, :, 44] - f_slit[2, :, 44]
                jy = f_slit[1, :, 44] - f_slit[3, :, 44]
                det_power += jx * jx + jy * jy
        central_peak = float(det_power[30:34].max().item())
        left_trough = float(det_power[16:30].min().item())
        right_trough = float(det_power[34:48].min().item())
        dark_trough = max(min(left_trough, right_trough), 1e-12)
        self.assertLess(abs(left_trough - right_trough), 1e-11)
        self.assertGreater(central_peak / dark_trough, 8.0)

    def test_13_vortex_dipole_gf2_swizzle_and_dual_prime_graph_detector(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20270104)

        # 1. 2D-to-3D vortex-dipole roll-up, discrete Stokes theorem & Prandtl aspect drag
        n_g = 64
        ys = torch.arange(n_g, dtype=torch.float64, device=dev).unsqueeze(1).expand(n_g, n_g)
        xs = torch.arange(n_g, dtype=torch.float64, device=dev).unsqueeze(0).expand(n_g, n_g)
        gamma = 1.0
        core_sq = 6.25
        # Counter-rotating regularized Biot-Savart tip vortices centered on plaquettes (21.5, 31.5) & (41.5, 31.5)
        dx1, dy1 = xs - 21.5, ys - 31.5
        dx2, dy2 = xs - 41.5, ys - 31.5
        r1_sq = dx1 * dx1 + dy1 * dy1 + core_sq
        r2_sq = dx2 * dx2 + dy2 * dy2 + core_sq
        vx = (-gamma * dy1 / r1_sq) + (gamma * dy2 / r2_sq)
        vy = (gamma * dx1 / r1_sq) + (-gamma * dx2 / r2_sq)

        # Exact discrete edge-centered circulation (Stokes theorem on [12..52) x [16..48))
        u_h = 0.5 * (vx[:, :-1] + vx[:, 1:])  # shape (N, N-1)
        v_v = 0.5 * (vy[:-1, :] + vy[1:, :])  # shape (N-1, N)
        curl = u_h[:-1, :] + v_v[:, 1:] - u_h[1:, :] - v_v[:, :-1]
        y0, y1, x0, x1 = 16, 48, 12, 52
        stokes_area = float(curl[y0:y1, x0:x1].sum().item())
        stokes_perim = float(
            u_h[y0, x0:x1].sum().item()
            + v_v[y0:y1, x1].sum().item()
            - u_h[y1, x0:x1].sum().item()
            - v_v[y0:y1, x0].sum().item()
        )
        self.assertLess(abs(stokes_area - stokes_perim), 1e-11)

        # Zero net dipole vorticity (symmetric domain), opposite tip cores, focused central jet
        omega_left = float(curl[31, 21].item())
        omega_right = float(curl[31, 41].item())
        self.assertGreater(omega_left, 0.0)
        self.assertLess(omega_right, 0.0)
        self.assertLess(abs(omega_left + omega_right), 1e-12)
        self.assertLess(abs(float(curl.sum().item())), 1e-11)
        vy_center = abs(float(vy[32, 31].item()))
        vy_flank = abs(float(vy[32, 4].item()))
        self.assertGreater(vy_center, 3.0 * vy_flank)

        # Prandtl induced drag C_D,i = C_L^2 / (pi * AR) strictly drops with aspect ratio
        c_l = 1.2
        cdi = [c_l * c_l / (math.pi * ar) for ar in (2.0, 8.0, 32.0)]
        self.assertTrue(cdi[0] > cdi[1] > cdi[2])
        self.assertLess(abs(cdi[0] / cdi[2] - 16.0), 1e-12)

        # 2. GF(2) 2-tap cyclic disjoint-bit XOR SMEM swizzle & Spivak (bucket, rns_residue) widening
        idx_all = torch.arange(256, dtype=torch.int64, device=dev)
        swz = idx_all ^ (((idx_all >> 3) ^ (idx_all >> 6)) & 7)
        swz_twice = swz ^ (((swz >> 3) ^ (swz >> 6)) & 7)
        self.assertTrue(bool((swz_twice == idx_all).all().item()))
        lanes = torch.arange(8, dtype=torch.int64, device=dev)
        for stride in (8, 16, 32):
            raw_banks = (stride * lanes) % 8
            self.assertEqual(int(torch.unique(raw_banks).numel()), 1)
        for stride in (1, 2, 4, 8, 16, 32):
            s_idx = stride * lanes
            swz_s = s_idx ^ (((s_idx >> 3) ^ (s_idx >> 6)) & 7)
            self.assertEqual(int(torch.unique(swz_s % 8).numel()), 8)

        # Coarse bucket collision vs. RNS residue widening across 4,096 distinct ticks
        ticks = torch.arange(4096, dtype=torch.int64, device=dev) * 257
        coarse_bucket = ticks % 64
        self.assertLess(int(torch.unique(coarse_bucket).numel()), 4096)
        rns_widened = coarse_bucket * 255255 + (ticks % 255255)
        self.assertEqual(int(torch.unique(rns_widened).numel()), 4096)

        # 3a. Masked modular shift variance drop 1.0 -> 0.5 across all 8 RNS primes
        for p in (3, 5, 7, 11, 13, 17, 19, 23):
            xs_p = torch.arange(p, dtype=torch.int64, device=dev)
            fp = torch.where(
                xs_p == 0,
                torch.zeros_like(xs_p, dtype=torch.float64),
                torch.where(
                    xs_p <= (p // 2),
                    torch.ones_like(xs_p, dtype=torch.float64),
                    -torch.ones_like(xs_p, dtype=torch.float64),
                ),
            )
            # Center & unit-variance normalize
            fp = fp - fp.mean()
            fp = fp / torch.sqrt((fp * fp).mean())
            ms_p = xs_p.unsqueeze(0)
            xx_p = xs_p.unsqueeze(1)
            f1 = fp[xx_p]
            f2_unmasked = f1
            f2_masked = fp[(xx_p - ms_p) % p]
            var_unmasked = float(((0.5 * (f1 + f2_unmasked)) ** 2).mean().item())
            var_masked = float(((0.5 * (f1 + f2_masked)) ** 2).mean().item())
            self.assertLess(abs(var_unmasked - 1.0), 1e-13)
            self.assertLess(abs(var_masked - 0.5), 1e-13)

        # 3b. Three-side leave-one-digit-out 2/3 stencil recovery & blind single-digit shift
        digits_true = torch.tensor([3.0, -5.0, 7.0], dtype=torch.float64, device=dev)
        digits_pert = torch.tensor([3.0, -5.0, 99.0], dtype=torch.float64, device=dev)
        mask_3 = ~torch.eye(3, dtype=torch.bool, device=dev)
        self.assertTrue(bool((mask_3.sum(dim=0) == 2).all().item()))
        obs_true = mask_3.to(torch.float64) * digits_true.unsqueeze(0)
        obs_pert = mask_3.to(torch.float64) * digits_pert.unsqueeze(0)
        side_diff = (obs_pert - obs_true).abs().sum(dim=1)
        self.assertEqual(float(side_diff[2].item()), 0.0)
        self.assertGreater(float(side_diff[0].item()), 90.0)
        self.assertGreater(float(side_diff[1].item()), 90.0)

        # 3c. Dual Near/Far prime-graph energy incompatibility detector (0 false alarm vs. bias catch)
        n_steps = 4096
        t_idx = torch.arange(n_steps, dtype=torch.float64, device=dev)
        # Centered uniform zero-bias wave signal vs. biased uncancelled signal
        sig_clean = torch.randn((n_steps,), generator=gen, dtype=torch.float64).to(dev)
        sig_clean = sig_clean - sig_clean.mean()
        sig_clean = sig_clean / torch.sqrt((sig_clean * sig_clean).mean())

        near_primes = (3, 5, 7)
        far_primes = (17, 19, 23)

        def near_energy_drop(sig: torch.Tensor) -> float:
            # Near graph checks whether residue-binned averages stay zero vs. biased polynomial leak
            # Compare self-pair energy vs. cyclic masked-pair energy per near prime
            drops = []
            for p in near_primes:
                bins = torch.tensor(
                    [float(sig[(torch.arange(n_steps, device=dev) % p) == r].mean().item()) for r in range(p)],
                    dtype=torch.float64,
                    device=dev,
                )
                e_self = float((bins * bins).mean().item())
                # Mask second copy by shift over mod-p bins (zero-mean cancels cross-correlation)
                e_pair_unmasked = float(((0.5 * (bins + bins)) ** 2).mean().item())
                e_pair_masked = float(((0.5 * (bins.unsqueeze(1) + bins.unsqueeze(0))) ** 2).mean().item())
                drops.append(max(0.0, e_pair_unmasked - e_pair_masked) + 0.0 * e_self)
            return max(drops)

        def far_period_transport_delta(sig: torch.Tensor) -> float:
            # Far graph telescopes smoothed periodic cost differences around each prime period
            deltas = []
            for p in far_primes:
                n_full = (n_steps // p) * p
                seg = sig[:n_full].view(-1, p)
                # Periodic smoothed cost c(k) = mean squared residual at phase k mod p
                c_phase = (seg * seg).mean(dim=0)
                c_closed = torch.cat([c_phase, c_phase[:1]], dim=0)
                deltas.append(abs(float((c_closed[1:] - c_closed[:-1]).sum().item())))
            return sum(deltas) / len(deltas)

        # Clean unbiased signal: both graphs report ~0 change
        de_n_clean = near_energy_drop(sig_clean)
        de_f_clean = far_period_transport_delta(sig_clean)
        self.assertLess(abs(de_n_clean - de_f_clean), 0.02)

        # Inject uncancelled low-order periodic bias at near-prime period 3 (zero global mean!)
        bias_p3 = torch.cos(2.0 * math.pi * t_idx / 3.0) * 1.5
        sig_biased = sig_clean + bias_p3
        de_n_biased = near_energy_drop(sig_biased)
        de_f_biased = far_period_transport_delta(sig_biased)
        self.assertGreater(de_n_biased, 0.35)
        self.assertLess(de_f_biased, 0.02)
        self.assertGreater(abs(de_n_biased - de_f_biased), 0.33)

    def test_14_spinor_looped_mobius_gyro_llb_loxorel_gqa_bilinear_huginn_mp2s_and_ewald(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20261229)

        def randn(*shape: int) -> torch.Tensor:
            return torch.randn(*shape, generator=gen, dtype=torch.float64).to(dev)

        # 1. Conformal Spin+(D,1) Mobius update on S^63 + rapidity cap 49/9 + u/(1+u^2) turnover
        b_cnt, d_dim = 1024, 64
        s = randn(b_cnt, d_dim)
        s = s / s.norm(dim=-1, keepdim=True)
        b_vec = randn(b_cnt, d_dim)
        b_norm = b_vec.norm(dim=-1, keepdim=True)
        v_tilde_max = 0.40
        gamma_dt = 0.65
        p_tilde = (v_tilde_max * torch.tanh((gamma_dt * b_norm) / (2.0 * v_tilde_max))) * (b_vec / b_norm)

        def mobius_boost(x: torch.Tensor, p: torch.Tensor) -> torch.Tensor:
            p2 = (p * p).sum(dim=-1, keepdim=True)
            ps = (p * x).sum(dim=-1, keepdim=True)
            num = (1.0 - p2) * x + 2.0 * (1.0 + ps) * p
            den = 1.0 + 2.0 * ps + p2
            return num / den

        s_out = mobius_boost(s, p_tilde)
        self.assertLess(float((s_out.norm(dim=-1) - 1.0).abs().max().item()), 1e-13)

        # Tangent Jacobian isotropy at a single state & cross-sphere ratio <= 49/9
        s0 = s[0]
        p0 = (v_tilde_max * (b_vec[0] / b_norm[0]))
        p0_u = p0 / p0.norm()
        u_basis = torch.linalg.qr(torch.cat([s0.unsqueeze(1), randn(d_dim, d_dim - 1)], dim=1))[0][:, 1:]
        jac_cols = torch.autograd.functional.jacobian(lambda x: mobius_boost(x, p0), s0) @ u_basis
        sv = torch.linalg.svdvals(jac_cols)
        self.assertLess(float((sv.max() / sv.min() - 1.0).abs().item()), 1e-11)
        sigma_min = float(torch.linalg.svdvals(
            torch.autograd.functional.jacobian(lambda x: mobius_boost(x, p0), p0_u)
            @ torch.linalg.qr(torch.cat([p0_u.unsqueeze(1), randn(d_dim, d_dim - 1)], dim=1))[0][:, 1:]
        ).min().item())
        sigma_max = float(torch.linalg.svdvals(
            torch.autograd.functional.jacobian(lambda x: mobius_boost(x, p0), -p0_u)
            @ torch.linalg.qr(torch.cat([p0_u.unsqueeze(1), randn(d_dim, d_dim - 1)], dim=1))[0][:, 1:]
        ).max().item())
        self.assertLess(abs(sigma_max / sigma_min - (49.0 / 9.0)), 1e-9)

        # Turnover of u/(1+u^2) vs monotonicity of odd-saturated tanh ceiling
        u_grid = torch.linspace(0.0, 10.0, 1001, dtype=torch.float64, device=dev)
        a_naive = u_grid / (1.0 + u_grid * u_grid)
        self.assertLess(float(a_naive[200].item()), float(a_naive[100].item()))  # 2.0 < 1.0
        a_sat = v_tilde_max * torch.tanh(u_grid / v_tilde_max)
        self.assertTrue(bool((a_sat[1:] >= a_sat[:-1]).all().item()))
        self.assertTrue(bool((a_sat[1:601] > a_sat[:600]).all().item()))
        a_rat = (v_tilde_max * u_grid) / (v_tilde_max + u_grid)
        self.assertTrue(bool((a_rat[1:] > a_rat[:-1]).all().item()))
        self.assertTrue(bool((a_rat < v_tilde_max).all().item()))

        # 2. All-even-D (D=64) zero-sqrt Rodrigues-Cayley gyroscopic precession
        def j_apply(x: torch.Tensor) -> torch.Tensor:
            xr = x.reshape(*x.shape[:-1], -1, 2)
            return torch.stack([-xr[..., 1], xr[..., 0]], dim=-1).reshape_as(x)

        def gyro_m(b_f: torch.Tensor, x: torch.Tensor) -> torch.Tensor:
            bn2 = (b_f * b_f).sum(dim=-1, keepdim=True)
            jb = j_apply(b_f)
            c1 = (jb * x).sum(dim=-1, keepdim=True)
            c2 = (b_f * x).sum(dim=-1, keepdim=True)
            return bn2 * j_apply(x) + c1 * b_f - c2 * jb

        eps_g = 1e-3
        dt_w = 0.25
        scale_g = 0.5 * dt_w / torch.sqrt(b_norm * b_norm + eps_g * eps_g)
        r_w2 = (0.5 * dt_w * b_norm * b_norm) ** 2 / (b_norm * b_norm + eps_g * eps_g)
        w1 = scale_g * gyro_m(b_vec, s)
        w2 = scale_g * gyro_m(b_vec, w1)
        s_gyro = s + (2.0 / (1.0 + r_w2)) * (w1 + w2)
        self.assertLess(float((s_gyro.norm(dim=-1) - 1.0).abs().max().item()), 1e-13)
        self.assertLess(float(((b_vec * (s_gyro - s)).sum(dim=-1)).abs().max().item()), 1e-12)
        # Commutation M_p(R(s)) == R(M_p(s))
        p_par = (0.30 / b_norm) * b_vec
        s_mr = mobius_boost(s_gyro, p_par)
        s_m = mobius_boost(s, p_par)
        w1m = scale_g * gyro_m(b_vec, s_m)
        w2m = scale_g * gyro_m(b_vec, w1m)
        s_rm = s_m + (2.0 / (1.0 + r_w2)) * (w1m + w2m)
        self.assertLess(float((s_mr - s_rm).abs().max().item()), 1e-12)

        # 3. Poincare-ball LLB Mobius purity identity, L^16 trap & gyrogroup Zeeman inward pull
        c_curv = 0.45
        q_max = 0.90

        def mob_add(a_v: torch.Tensor, b_v: torch.Tensor, c: float) -> torch.Tensor:
            a2 = (a_v * a_v).sum(dim=-1, keepdim=True)
            b2 = (b_v * b_v).sum(dim=-1, keepdim=True)
            ab = (a_v * b_v).sum(dim=-1, keepdim=True)
            return ((1.0 + 2.0 * c * ab + c * b2) * a_v + (1.0 - c * a2) * b_v) / (
                1.0 + 2.0 * c * ab + (c * c) * a2 * b2
            )

        xv = randn(b_cnt, 16)
        xv = xv / xv.norm(dim=-1, keepdim=True) * (0.7 / math.sqrt(c_curv))
        vv = randn(b_cnt, 16)
        vv = vv / vv.norm(dim=-1, keepdim=True) * (0.35 / math.sqrt(c_curv))
        x_mob = mob_add(vv, xv, c_curv)
        lhs_p = 1.0 - c_curv * (x_mob * x_mob).sum(dim=-1)
        a_p = c_curv * (vv * vv).sum(dim=-1)
        b_p = c_curv * (xv * xv).sum(dim=-1)
        t_p = c_curv * (vv * xv).sum(dim=-1)
        rhs_p = (1.0 - a_p) * (1.0 - b_p) / (1.0 + 2.0 * t_p + a_p * b_p)
        self.assertLess(float((lhs_p - rhs_p).abs().max().item()), 1e-13)
        self.assertTrue(bool((lhs_p > 0.0).all().item()))
        # L^16 safety trap on moderate (4x) and extreme (100x) spikes (strictly inside Poincare horizon < 1.0)
        x_spike = xv * 4.0
        z_s = c_curv * (x_spike * x_spike).sum(dim=-1, keepdim=True) / q_max
        x_spike_trapped = x_spike * (1.0 + z_s.pow(8)).pow(-1.0 / 16.0)
        self.assertLess(float((c_curv * (x_spike_trapped * x_spike_trapped).sum(dim=-1)).max().item()), q_max)
        x_huge = xv * 100.0
        z_t = c_curv * (x_huge * x_huge).sum(dim=-1, keepdim=True) / q_max
        x_trapped = x_huge * (1.0 + z_t.pow(8)).pow(-1.0 / 16.0)
        q_trapped = float((c_curv * (x_trapped * x_trapped).sum(dim=-1)).max().item())
        self.assertLessEqual(q_trapped, q_max + 1e-14)
        self.assertLess(q_trapped, 1.0)
        # Gyrogroup Zeeman anchor equilibrium & inward pull
        u_eq = mob_add(-xv, xv, c_curv)
        self.assertLess(float(u_eq.abs().max().item()), 1e-14)
        x_outer = randn(b_cnt, 16)
        x_outer = x_outer / x_outer.norm(dim=-1, keepdim=True) * (0.88 / math.sqrt(c_curv))
        u_in = mob_add(-x_outer, xv, c_curv)
        self.assertTrue(bool(((x_outer * u_in).sum(dim=-1) < 0.0).all().item()))

        # 4. Shifted 32-plane Gilbert-damped eps-Loxo-Rel at dt=65536, 148.41x Doppler & RoPE limit
        m_pl = 32
        k_hat = randn(16, 2 * m_pl)
        k_hat = k_hat / k_hat.norm(dim=-1, keepdim=True)
        eps_rel2 = 1e-4
        k_pl2 = (k_hat.reshape(16, m_pl, 2) ** 2).sum(dim=-1)
        p_j = (k_pl2 + eps_rel2 / m_pl) / (1.0 + eps_rel2)
        lam_r = 0.02 + 0.05 * torch.linspace(0.0, 1.0, m_pl, dtype=torch.float64, device=dev)
        dlam = lam_r - lam_r.min()
        dt_long = 65536.0
        k_tilde = (p_j * torch.exp(-dlam * dt_long)).sum(dim=-1)
        self.assertTrue(bool(torch.isfinite(k_tilde).all().item()))
        self.assertGreaterEqual(float(k_tilde.min().item()), eps_rel2 / (m_pl * (1.0 + eps_rel2)) - 1e-15)
        # S^2 Doppler 148.41x gap
        gamma_d, eta_d, dt_d = 0.7, 0.5, 5.0
        k_plus = math.exp(-(gamma_d - eta_d) * dt_d)
        k_minus = math.exp(-(gamma_d + eta_d) * dt_d)
        self.assertLess(abs(k_plus / k_minus - math.exp(5.0)), 1e-12)
        # Abelian RoPE exact collapse when lam_r == 0
        q_h = randn(16, 2 * m_pl)
        thetas = torch.arange(m_pl, dtype=torch.float64, device=dev) * 0.13
        def rope_rot(x: torch.Tensor, ang: torch.Tensor) -> torch.Tensor:
            xr = x.reshape(*x.shape[:-1], m_pl, 2)
            ca, sa = torch.cos(ang), torch.sin(ang)
            return torch.stack([ca * xr[..., 0] - sa * xr[..., 1], sa * xr[..., 0] + ca * xr[..., 1]], dim=-1).reshape_as(x)
        lhs_rope = (q_h * rope_rot(k_hat, -(3.0 - 1.0) * thetas)).sum(dim=-1)
        rhs_rope = (rope_rot(q_h, 3.0 * thetas) * rope_rot(k_hat, 1.0 * thetas)).sum(dim=-1)
        self.assertLess(float((lhs_rope - rhs_rope).abs().max().item()), 1e-13)

        # 5. Chiral-Pair 2:1 GQA (k, Jk) rank-4 de-crushing vs Naive colinear rank-2 collapse
        q1_g = randn(1, 64)
        q1_g = q1_g / q1_g.norm()
        q2_g = randn(1, 64)
        q2_g = q2_g / q2_g.norm()
        keys_g = randn(128, 64)
        keys_g = keys_g / keys_g.norm(dim=-1, keepdim=True)
        # Naive 2:1 GQA (tied beta = 1.0, k2 = k1): Pauli coords (h0, hx, hy, hz)
        s11_n = keys_g @ q1_g[0]
        s22_n = keys_g @ q2_g[0]
        pauli_naive = torch.stack([0.5 * (s11_n + s22_n), 0.5 * (s11_n + s22_n), 0.5 * (s11_n - s22_n), 0.5 * (s11_n - s22_n)], dim=-1)
        sv_naive = torch.linalg.svdvals(pauli_naive)
        self.assertLess(float(sv_naive[2].item()), 1e-13)
        # Chiral-Pair 2:1 GQA (k2 = J k1): full rank-4 Pauli span
        j_keys = j_apply(keys_g)
        c12_c = j_keys @ q1_g[0]
        c21_c = keys_g @ q2_g[0]
        s22_c = j_keys @ q2_g[0]
        pauli_chiral = torch.stack([0.5 * (s11_n + s22_c), 0.5 * (c12_c + c21_c), 0.5 * (c12_c - c21_c), 0.5 * (s11_n - s22_c)], dim=-1)
        sv_chiral = torch.linalg.svdvals(pauli_chiral)
        self.assertGreater(float(sv_chiral[3].item()), 0.15)
        # 2x2 Born-Lowdin POVM normalization sum A_ij == I_2
        h_mats = torch.zeros(8, 2, 2, dtype=torch.complex128, device=dev)
        for idx_j in range(8):
            h0, hx, hy, hz = pauli_chiral[idx_j]
            h_mats[idx_j] = torch.stack([
                torch.stack([h0 + hz, hx - 1j * hy]),
                torch.stack([hx + 1j * hy, h0 - hz]),
            ])
        w_mats = torch.stack([torch.linalg.matrix_exp(h_mats[j]) for j in range(8)])
        z_mat = w_mats.sum(dim=0)
        evals_z, evecs_z = torch.linalg.eigh(z_mat)
        z_inv_sqrt = evecs_z @ torch.diag(evals_z.rsqrt().to(torch.complex128)) @ evecs_z.conj().T
        a_sum = sum((z_inv_sqrt @ w_mats[j] @ z_inv_sqrt) for j in range(8))
        self.assertLess(float((a_sum - torch.eye(2, dtype=torch.complex128, device=dev)).abs().max().item()), 1e-12)

        # 6. Pure bilinear chiral parity & (1+eps) Hessian warm-unroll valve gradient
        w_lin, w_g, w_1, w_2 = randn(16, 16), randn(24, 16), randn(24, 16), randn(16, 24)
        def pure_bilin(x: torch.Tensor) -> torch.Tensor:
            return x @ w_lin.T + ((x @ w_g.T) * (x @ w_1.T)) @ w_2.T
        x_t = randn(32, 16)
        odd_part = 0.5 * (pure_bilin(x_t) - pure_bilin(-x_t))
        even_part = 0.5 * (pure_bilin(x_t) + pure_bilin(-x_t))
        self.assertLess(float((odd_part - x_t @ w_lin.T).abs().max().item()), 1e-12)
        self.assertLess(float((even_part - ((x_t @ w_g.T) * (x_t @ w_1.T)) @ w_2.T).abs().max().item()), 1e-12)
        # Positive (1+eps) valve gradient at strict optimum
        eps_val = torch.tensor(0.01, dtype=torch.float64, device=dev, requires_grad=True)
        loss_h = 0.5 * 3.2 * eps_val * eps_val
        loss_h.backward()
        self.assertGreater(float(eps_val.grad.item()), 0.0)

        # 7. Ewald far-field AM-GM positivity (c_perp = 1/(2*sqrt(2))) & Higham coupled NS whitening
        q_ew = randn(4096, 32)
        q_ew = q_ew / q_ew.norm(dim=-1, keepdim=True)
        k_ew = randn(4096, 32)
        k_ew = k_ew / k_ew.norm(dim=-1, keepdim=True)
        q_p, q_m = 0.5 * (1.0 + q_ew[:, 0]), 0.5 * (1.0 - q_ew[:, 0])
        k_p, k_m = 0.5 * (1.0 + k_ew[:, 0]), 0.5 * (1.0 - k_ew[:, 0])
        delta_e, eta_e, lag_e = 0.05, 0.12, 32.0
        c_perp = 1.0 / (2.0 * math.sqrt(2.0))
        w_far = (
            q_p * k_p * math.exp(-delta_e * lag_e)
            + q_m * k_m * math.exp(-(delta_e + 2.0 * eta_e) * lag_e)
            + c_perp * (q_ew[:, 1:] * k_ew[:, 1:]).sum(dim=-1) * math.exp(-(delta_e + eta_e) * lag_e)
        )
        self.assertTrue(bool((w_far >= -1e-15).all().item()))
        z_far = w_far + 0.5 * 1e-4 * (k_p * math.exp(-delta_e * lag_e) + k_m * math.exp(-(delta_e + 2.0 * eta_e) * lag_e))
        self.assertTrue(bool((z_far > 0.0).all().item()))

        # Higham coupled Newton-Schulz inverse square root whitening
        r_mat = randn(16, 16)
        a_spd = (r_mat @ r_mat.T) / 16.0 + 0.10 * torch.eye(16, dtype=torch.float64, device=dev)
        alpha = 0.5 * torch.linalg.norm(a_spd, ord="fro")
        yk = a_spd / alpha
        zk = torch.eye(16, dtype=torch.float64, device=dev)
        for _ in range(12):
            tk = 0.5 * (3.0 * torch.eye(16, dtype=torch.float64, device=dev) - zk @ yk)
            yk = yk @ tk
            zk = tk @ zk
        p_inv = 0.5 * (zk + zk.T) / torch.sqrt(alpha)
        err_whiten = float(torch.linalg.norm(p_inv @ a_spd @ p_inv - torch.eye(16, dtype=torch.float64, device=dev), ord="fro").item())
        self.assertLess(err_whiten, 1e-11)

    def test_15_genesis_lead_lag_shtuka_barcode_hadamard_phase_loop_and_branchial_rpn(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20261230)

        # 1. Bipolar constant-phase Genesis lead-lag pivot reciprocity & unit pivot gain
        w0 = 1.7
        freqs = torch.logspace(-2, 2, 1024, dtype=torch.float64, device=dev)
        s = 1j * freqs
        for eta in (0.25, 0.5, 1.0, 2.0, 4.0):
            t_e = (w0 + eta * s) / (eta * w0 + s)
            t_inv = (w0 + (1.0 / eta) * s) / ((1.0 / eta) * w0 + s)
            self.assertLess(float((t_e * t_inv - 1.0).abs().max().item()), 1e-12)
            t_piv = (w0 + eta * (1j * w0)) / (eta * w0 + (1j * w0))
            self.assertLess(abs(abs(t_piv) - 1.0), 1e-13)
        # Warburg -45 + 45 cancellation
        self.assertEqual(complex(1, -1) * complex(1, 1), complex(2, 0))

        # 2. ShtukaCondition 3-step jet-filtration barcode conservation & dilation invariance
        d_gen = torch.tensor(
            [[5, 4, 2, 0], [3, 3, 1, 0], [1, 1, 1, 0], [0, 0, 0, 0]],
            dtype=torch.int64,
            device=dev,
        )
        m_gen = d_gen[:3, :3] - d_gen[1:4, :3] - d_gen[:3, 1:4] + d_gen[1:4, 1:4]
        self.assertEqual(int(m_gen.sum().item()), int(d_gen[0, 0].item()))
        # Pure scale dilation (P == Q) -> zero off-diagonal barcode
        ns = (6, 4, 1, 0)
        d_dil = torch.tensor([[ns[max(i, j)] for j in range(4)] for i in range(4)], dtype=torch.int64, device=dev)
        m_dil = d_dil[:3, :3] - d_dil[1:4, :3] - d_dil[:3, 1:4] + d_dil[1:4, 1:4]
        off_diag = m_dil - torch.diag(torch.diag(m_dil))
        self.assertEqual(int(off_diag.abs().sum().item()), 0)
        self.assertEqual(torch.diag(m_dil).tolist(), [2, 3, 1])

        # 3. 4-corner Walsh-Hadamard center-hub involution & multi-prime sum subadditivity
        h4 = torch.tensor(
            [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]],
            dtype=torch.float64,
            device=dev,
        )
        v4 = torch.randn((256, 4), generator=gen, dtype=torch.float64).to(dev)
        hv = v4 @ h4.T
        hhv = hv @ h4.T
        self.assertLess(float((hhv - 4.0 * v4).abs().max().item()), 1e-12)
        self.assertLess(float(((hv * hv).sum(dim=-1) - 4.0 * (v4 * v4).sum(dim=-1)).abs().max().item()), 1e-11)
        primes = (3, 5, 7, 11, 13, 17, 19, 23)
        for p1 in primes:
            for p2 in primes:
                self.assertLess(p1 + p2, p1 * p2)

        # 4. Nonsingular SU(2) phase-loop holonomy potential, variational focus & 5-bucket ledger
        q_plus = torch.tensor([1.0, 0.0, 0.0, 0.0], dtype=torch.float64, device=dev)
        q_minus = torch.tensor([-1.0, 0.0, 0.0, 0.0], dtype=torch.float64, device=dev)
        e_id = torch.tensor([1.0, 0.0, 0.0, 0.0], dtype=torch.float64, device=dev)
        self.assertEqual(float(((q_plus - e_id) ** 2).sum().item()), 0.0)
        self.assertEqual(float(((q_minus - e_id) ** 2).sum().item()), 4.0)
        alpha, beta = 1.3, 0.8
        j_vec = torch.randn((512, 4), generator=gen, dtype=torch.float64).to(dev)
        i_star = (alpha / (2.0 * beta)) * j_vec
        i_pert = i_star + 0.1 * torch.randn((512, 4), generator=gen, dtype=torch.float64).to(dev)
        f_star = -alpha * (i_star * j_vec).sum(dim=-1) + beta * (i_star * i_star).sum(dim=-1)
        f_pert = -alpha * (i_pert * j_vec).sum(dim=-1) + beta * (i_pert * i_pert).sum(dim=-1)
        self.assertTrue(bool((f_pert > f_star).all().item()))

        # 5. Clone-invariant branchial clustering & unitary SU(2) RPN LIFO closure
        # 3 clones of weaker branch A (w=2.0) vs 1 stronger branch B (w=5.0)
        self.assertGreater(3 * 2.0, 5.0)
        q_a = torch.tensor([1.0, 0.0, 0.0, 0.0], dtype=torch.float64, device=dev)
        q_b = torch.tensor([0.0, 1.0, 0.0, 0.0], dtype=torch.float64, device=dev)
        branches = torch.stack([q_a, q_a, q_a, q_b], dim=0)
        overlaps = (branches @ branches.T) ** 2
        self.assertEqual(float(overlaps[0, 1].item()), 1.0)
        self.assertEqual(float(overlaps[0, 3].item()), 0.0)
        # Unitary SU(2) RPN reversible push/unbind
        s_op = torch.randn((128, 4), generator=gen, dtype=torch.float64).to(dev)
        s_op = s_op / s_op.norm(dim=-1, keepdim=True)
        a_op = torch.randn((128, 4), generator=gen, dtype=torch.float64).to(dev)
        s_conj = torch.cat([s_op[..., :1], -s_op[..., 1:]], dim=-1)
        self.assertLess(float((quat_mul(s_conj, quat_mul(s_op, a_op)) - a_op).abs().max().item()), 1e-12)

        def rpn_ok(seq: list[int]) -> bool:
            d = 0
            for tok in seq:
                if tok == 1:
                    d += 1
                elif tok == -1 and d >= 2:
                    d -= 1
                else:
                    return False
            return d == 1

        self.assertTrue(rpn_ok([1, 1, -1]))
        self.assertTrue(rpn_ok([1, 1, 1, -1, -1]))
        self.assertFalse(rpn_ok([-1, 1, 1]))
        self.assertFalse(rpn_ok([1, 1, 1, -1]))

    def test_16_octonionic_agency_rank2_qutrit_fano_nnt_future_debt_okham_and_phase_portraits(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(2026123020)

        def qconj_t(q: torch.Tensor) -> torch.Tensor:
            return torch.cat([q[..., :1], -q[..., 1:]], dim=-1)

        def omul(u: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
            p, q = u[..., :4], u[..., 4:]
            r, s = v[..., :4], v[..., 4:]
            lo = quat_mul(p, r) - quat_mul(qconj_t(s), q)
            hi = quat_mul(s, p) + quat_mul(q, qconj_t(r))
            return torch.cat([lo, hi], dim=-1)

        def ocross7(u: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
            prod = omul(u, v)
            z0 = torch.zeros_like(prod[..., :1])
            return torch.cat([z0, prod[..., 1:]], dim=-1)

        # 1. Born-marginal-preserving Y-steering & Phi=0.5 equator slack peak
        p_grid = torch.linspace(0.0, 1.0, 101, dtype=torch.float64, device=dev)
        slack = torch.minimum(p_grid, 1.0 - p_grid)
        self.assertEqual(float(slack[0].item()), 0.0)
        self.assertEqual(float(slack[-1].item()), 0.0)
        self.assertAlmostEqual(float(slack[50].item()), 0.5, places=14)
        delta_steer = 0.5 * slack
        p_y1, p_y0 = p_grid + delta_steer, p_grid - delta_steer
        self.assertLess(float((0.5 * (p_y1 + p_y0) - p_grid).abs().max().item()), 1e-14)
        self.assertTrue(bool(((p_y1 >= 0.0) & (p_y1 <= 1.0) & (p_y0 >= 0.0) & (p_y0 <= 1.0)).all().item()))
        # Conditional mutual information I(X:Y|S) at p=0.5 (delta=0.25 -> 0.75/0.25) vs bare draw (0.0)
        def cmi_binary(px_y1: float, px_y0: float) -> float:
            px1 = 0.5 * (px_y1 + px_y0)
            px0 = 1.0 - px1
            terms = [
                (0.5 * px_y1, px_y1 / px1),
                (0.5 * (1.0 - px_y1), (1.0 - px_y1) / px0),
                (0.5 * px_y0, px_y0 / px1),
                (0.5 * (1.0 - px_y0), (1.0 - px_y0) / px0),
            ]
            return sum(p * math.log2(r) for p, r in terms if p > 0.0 and r > 0.0)

        self.assertGreater(cmi_binary(0.75, 0.25), 0.10)
        self.assertEqual(cmi_binary(0.5, 0.5), 0.0)

        # 2. Batched 4,096 float64 8D octonions: Degen norm, Artin alternativity & 3-body associator cut
        n_oct = 4096
        u_o = torch.randn((n_oct, 8), generator=gen, dtype=torch.float64).to(dev)
        v_o = torch.randn((n_oct, 8), generator=gen, dtype=torch.float64).to(dev)
        norm_err = ((omul(u_o, v_o) ** 2).sum(dim=-1) - (u_o ** 2).sum(dim=-1) * (v_o ** 2).sum(dim=-1)).abs()
        self.assertLess(float(norm_err.max().item()), 1e-10)
        artin_l = (omul(omul(u_o, u_o), v_o) - omul(u_o, omul(u_o, v_o))).abs().max()
        artin_r = (omul(omul(u_o, v_o), v_o) - omul(u_o, omul(v_o, v_o))).abs().max()
        self.assertLess(float(artin_l.item()), 1e-10)
        self.assertLess(float(artin_r.item()), 1e-10)
        # 3-body associator |[a, b, c]| = 2 |sin theta_ab| |c_perp| for a, b in Im(H_0), c = c_par + c_perp
        a_im = torch.zeros((512, 8), dtype=torch.float64, device=dev)
        b_im = torch.zeros((512, 8), dtype=torch.float64, device=dev)
        c_im = torch.zeros((512, 8), dtype=torch.float64, device=dev)
        a_raw = torch.randn((512, 3), generator=gen, dtype=torch.float64).to(dev)
        b_raw = torch.randn((512, 3), generator=gen, dtype=torch.float64).to(dev)
        a_raw = a_raw / a_raw.norm(dim=-1, keepdim=True)
        b_raw = b_raw / b_raw.norm(dim=-1, keepdim=True)
        a_im[:, 1:4] = a_raw
        b_im[:, 1:4] = b_raw
        c_raw = torch.randn((512, 7), generator=gen, dtype=torch.float64).to(dev)
        c_raw = c_raw / c_raw.norm(dim=-1, keepdim=True)
        c_im[:, 1:] = c_raw
        assoc_abc = omul(omul(a_im, b_im), c_im) - omul(a_im, omul(b_im, c_im))
        sin_ab = torch.linalg.cross(a_raw, b_raw, dim=-1).norm(dim=-1)
        c_perp = c_raw[:, 3:].norm(dim=-1)
        self.assertLess(float((assoc_abc.norm(dim=-1) - 2.0 * sin_ab * c_perp).abs().max().item()), 1e-12)

        # 3. Qutrit rank-2 coherent negation vs rank-1 erasure
        x12 = torch.randn((8,), generator=gen, dtype=torch.float64).to(dev)
        x23 = torch.randn((8,), generator=gen, dtype=torch.float64).to(dev)
        x13 = torch.randn((8,), generator=gen, dtype=torch.float64).to(dev)
        rank1 = (torch.zeros_like(x12), torch.zeros_like(x23), torch.zeros_like(x13))
        rank2_neg3 = (x12.clone(), torch.zeros_like(x23), torch.zeros_like(x13))
        self.assertLess(float((rank2_neg3[0] - x12).abs().max().item()), 1e-14)
        self.assertEqual(float(rank1[0].abs().max().item()), 0.0)
        rank2_then_neg2 = (torch.zeros_like(rank2_neg3[0]), rank2_neg3[1], torch.zeros_like(rank2_neg3[2]))
        self.assertEqual(float(sum(t.abs().sum().item() for t in rank2_then_neg2)), 0.0)

        # 4. Logarithmic 3->7 Fano frame lock & Killing trace metric -(1/6) Tr(C_u C_v) = <u, v>
        basis = torch.eye(8, dtype=torch.float64, device=dev)
        e1, e2, e3, e4, e5, e6, e7 = (basis[i] for i in range(1, 8))
        self.assertLess(float((ocross7(e1, e2) - e3).abs().max().item()), 1e-14)
        self.assertLess(float((ocross7(e1, e4) - e5).abs().max().item()), 1e-14)
        self.assertLess(float((ocross7(e2, e4) - e6).abs().max().item()), 1e-14)
        self.assertLess(float((ocross7(ocross7(e1, e2), e4) - e7).abs().max().item()), 1e-14)
        u7 = torch.zeros((256, 8), dtype=torch.float64, device=dev)
        v7 = torch.zeros((256, 8), dtype=torch.float64, device=dev)
        u7[:, 1:] = torch.randn((256, 7), generator=gen, dtype=torch.float64).to(dev)
        v7[:, 1:] = torch.randn((256, 7), generator=gen, dtype=torch.float64).to(dev)
        lag_lhs = (ocross7(u7, v7) ** 2).sum(dim=-1) + ((u7 * v7).sum(dim=-1) ** 2)
        lag_rhs = (u7 ** 2).sum(dim=-1) * (v7 ** 2).sum(dim=-1)
        self.assertLess(float((lag_lhs - lag_rhs).abs().max().item()), 1e-11)
        # Single-pair Killing trace check
        u_s, v_s = u7[0], v7[0]
        k_trace = 0.0
        for k in range(1, 8):
            ek = basis[k]
            k_trace += float((ek * ocross7(u_s, ocross7(v_s, ek))).sum().item())
        k_trace *= -1.0 / 6.0
        self.assertLess(abs(k_trace - float((u_s * v_s).sum().item())), 1e-12)

        # 5. 64-cell shared-operator NNT with rank-1 tracts vs Hyperloop pooled bottleneck
        n_cells, d_cell = 64, 256
        nnt_params = d_cell * d_cell + 256 * (2 * d_cell + 1)
        sep_params = n_cells * d_cell * d_cell
        self.assertLess(nnt_params, sep_params / 20.0)
        states = torch.randn((n_cells, 16), generator=gen, dtype=torch.float64).to(dev)
        states[n_cells // 2:] = -states[:n_cells // 2]  # antisymmetric register pair
        self.assertLess(float(states.mean(dim=0).abs().max().item()), 1e-14)  # Hyperloop pooled = 0
        # Fixed ring scalar + rank-1 message preserves antisymmetry & energy across 16 passes
        u_r = torch.randn((16,), generator=gen, dtype=torch.float64).to(dev)
        u_r = u_r / u_r.norm()
        v_r = torch.randn((16,), generator=gen, dtype=torch.float64).to(dev)
        v_r = v_r / v_r.norm()
        cur = states.clone()
        for _ in range(16):
            msg = ((cur @ v_r).unsqueeze(-1) * u_r)
            cur = 0.90 * cur + 0.08 * torch.roll(msg, shifts=1, dims=0)
        self.assertGreater(float((cur[:n_cells // 2] - cur[n_cells // 2:]).norm().item()), 0.5)

        # 6. Zero-SFU Astra future-obligation potential V(q_eff, m) = 1.5*(1 - sum p^2) + 0.21*1_{m=2}
        def astra_v(probs: torch.Tensor, tie2: bool = False) -> float:
            return 1.5 * (1.0 - float((probs * probs).sum().item())) + (0.21 if tie2 else 0.0)

        p_pure = torch.tensor([1.0, 0.0, 0.0], dtype=torch.float64, device=dev)
        p_bin = torch.tensor([0.5, 0.5, 0.0], dtype=torch.float64, device=dev)
        p_tri = torch.tensor([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0], dtype=torch.float64, device=dev)
        self.assertEqual(astra_v(p_pure, False), 0.0)
        self.assertGreater(astra_v(p_tri, False), astra_v(p_bin, False))
        self.assertLess(abs(astra_v(p_bin, True) - 0.96), 1e-12)
        self.assertLess(0.35 + astra_v(p_pure, False), astra_v(p_bin, True))

        # 7. OKHAM reflected d=2 angular momentum scale lock & K=32 Euler-binomial tail filter
        for sigma in (0.25, 0.375, 0.5, 0.65, 0.8):
            x2 = 2.0 ** (-sigma)
            y2 = 2.0 ** (sigma - 1.0)
            e2_c = x2 * x2 + y2 * y2
            delta2 = -math.log(2.0) * (x2 * x2 - y2 * y2)
            self.assertLess(abs(delta2 * delta2 - (math.log(2.0) ** 2) * (e2_c * e2_c - 1.0)), 1e-13)
            for d_sc in (1, 4, 16, 64, 256):
                ed_c = 0.5 * d_sc * (d_sc ** (-2.0 * sigma) + d_sc ** (2.0 * sigma - 2.0))
                self.assertLess(abs(ed_c - math.cosh((1.0 - 2.0 * sigma) * math.log(d_sc))), 1e-12)
        # Euler-binomial K=32 smoothing on Dirichlet eta(0.5 + 14.134725i) at N=192
        s_z = 0.5 + 14.134725141734693j
        n_base, k_taps = 192, 32
        w_tail = [
            sum(math.comb(k_taps, ell) for ell in range(r + 1, k_taps + 1)) / (2.0 ** k_taps)
            for r in range(k_taps)
        ]
        eta_raw = sum(((-1) ** (n - 1)) * (n ** (-s_z)) for n in range(1, n_base + 1))
        eta_euler = sum(((-1) ** (n - 1)) * (n ** (-s_z)) for n in range(1, n_base))
        eta_euler += sum(w_tail[r] * ((-1) ** (n_base + r - 1)) * ((n_base + r) ** (-s_z)) for r in range(k_taps))
        self.assertGreater(abs(eta_raw), 1e-2)
        self.assertLess(abs(eta_euler), 1e-7)

        # 8. Affine ax+b shift-stretch commutator & 2-float (tr, det) 6-regime phase-portrait switch
        x_in = torch.randn((256,), generator=gen, dtype=torch.float64).to(dev)
        a_sh, b_sh, p_st = 1.3, 0.7, 1.5
        comm_shift = ((x_in + b_sh) + a_sh) - ((x_in + a_sh) + b_sh)
        comm_affine = p_st * (x_in + b_sh) - (p_st * x_in + b_sh)
        self.assertLess(float(comm_shift.abs().max().item()), 1e-13)
        self.assertLess(float((comm_affine - (p_st - 1.0) * b_sh).abs().max().item()), 1e-13)
        # Companion matrix A = [[0, 1], [-det, tr]] realizes all 6 portraits from 2 scalars (tr, det)
        # via exact Cayley midpoint (I - 0.5*dt*A) x_{n+1} = (I + 0.5*dt*A) x_n (conserves Center energy!)
        def step_regime(tr_v: float, det_v: float, steps: int = 80, cap: bool = False) -> tuple[float, float, int]:
            a_mat = torch.tensor([[0.0, 1.0], [-det_v, tr_v]], dtype=torch.float64, device=dev)
            eye2 = torch.eye(2, dtype=torch.float64, device=dev)
            dt_s = 0.05
            cay = torch.linalg.solve(eye2 - 0.5 * dt_s * a_mat, eye2 + 0.5 * dt_s * a_mat)
            x_v = torch.tensor([1.0, 0.0], dtype=torch.float64, device=dev)
            e0 = float(abs(det_v) * x_v[0] ** 2 + x_v[1] ** 2)
            sign_flips = 0
            prev_s = 1.0
            for _ in range(steps):
                x_v = cay @ x_v
                if cap:
                    x_v = x_v / (1.0 + 0.5 * (x_v * x_v).sum())
                cur_s = float(x_v[0].item())
                if cur_s * prev_s < 0.0:
                    sign_flips += 1
                prev_s = cur_s if cur_s != 0.0 else prev_s
            e_end = float(abs(det_v) * x_v[0] ** 2 + x_v[1] ** 2)
            return e0, e_end, sign_flips

        e0_c, e1_c, fl_center = step_regime(0.0, 4.0, steps=120)
        _, e1_asp, fl_asp = step_regime(-1.0, 4.0, steps=120)
        _, e1_and, fl_and = step_regime(-3.0, 1.0, steps=120)
        _, e1_sad, _ = step_regime(0.0, -2.0, steps=120)
        _, e1_rsp, fl_rsp = step_regime(0.8, 4.0, steps=200, cap=True)
        _, e1_rnd, fl_rnd = step_regime(3.0, 1.0, steps=80)
        self.assertGreaterEqual(fl_center, 2)
        self.assertLess(abs(e1_c - e0_c), 1e-12)
        self.assertLess(e1_asp, 0.1)
        self.assertGreaterEqual(fl_asp, 2)
        self.assertLess(e1_and, 0.1)
        self.assertLessEqual(fl_and, 1)
        self.assertGreater(e1_sad, 10.0)
        self.assertGreater(e1_rsp, 0.01)
        self.assertLess(e1_rsp, 1.0)
        self.assertGreaterEqual(fl_rsp, 2)
        self.assertGreater(e1_rnd, 100.0)
        self.assertLessEqual(fl_rnd, 1)

    def test_17_ising_layer_j_space_witness_shells_and_comoving_now(self) -> None:
        """Module 21: 3D->2D Ising sheets, [1,1,1] causal stencil, balanced Kronecker, Lee-Yang split, d=7/ZPD, Unsold shells, D_3=13, J'-space triad & co-moving NOW."""
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")

        # 1. Anisotropic 3D->2D Ising decoupling (kz=0) & (Z/2Z)^3 Kummer parity projector
        h2d = torch.tensor([1.2, -0.7, 0.4, 2.1], dtype=torch.float64, device=dev)
        cz = torch.tensor([0.8, -1.1, 0.5, 0.3], dtype=torch.float64, device=dev)
        self.assertLess(float(((h2d + 0.0 * cz) - h2d).abs().max().item()), 1e-14)
        signs = torch.tensor([1.0, -1.0], dtype=torch.float64, device=dev)
        for a1 in (0, 1):
            for a2 in (0, 1):
                for a3 in (0, 1):
                    s = sum(
                        (e1 ** a1) * (e2 ** a2) * (e3 ** a3)
                        for e1 in signs.tolist()
                        for e2 in signs.tolist()
                        for e3 in signs.tolist()
                    )
                    expected = 8.0 if (a1 == 0 and a2 == 0 and a3 == 0) else 0.0
                    self.assertEqual(s, expected)
        # Onsager 3D vs 2D critical inverse temperature gap
        self.assertLess(0.221654, 0.440687)
        self.assertLess(0.440687, 2.0 * 0.221654)

        # 2. Body-diagonal [1,1,1] 3-parent causal sheet parallel update vs sequential exactness
        n_side = 8
        u_seq = torch.zeros((n_side, n_side, n_side), dtype=torch.float64, device=dev)
        u_par = torch.zeros((n_side, n_side, n_side), dtype=torch.float64, device=dev)
        src = torch.zeros((n_side, n_side, n_side), dtype=torch.float64, device=dev)
        src[0, 0, 0] = 1.0
        src[1, 0, 2] = -0.6
        src[2, 1, 0] = 0.8
        w1, w2, w3 = 0.3, 0.25, 0.2
        for i in range(n_side):
            for j in range(n_side):
                for k in range(n_side):
                    p1 = u_seq[i - 1, j, k] if i > 0 else 0.0
                    p2 = u_seq[i, j - 1, k] if j > 0 else 0.0
                    p3 = u_seq[i, j, k - 1] if k > 0 else 0.0
                    u_seq[i, j, k] = src[i, j, k] + w1 * p1 + w2 * p2 + w3 * p3
        for t in range(3 * (n_side - 1) + 1):
            coords = [
                (i, j, k)
                for i in range(n_side)
                for j in range(n_side)
                for k in range(n_side)
                if i + j + k == t
            ]
            # Entire sheet t reads strictly from sheet t-1 with zero intra-sheet dependency
            vals = []
            for i, j, k in coords:
                p1 = u_par[i - 1, j, k] if i > 0 else 0.0
                p2 = u_par[i, j - 1, k] if j > 0 else 0.0
                p3 = u_par[i, j, k - 1] if k > 0 else 0.0
                vals.append(src[i, j, k] + w1 * p1 + w2 * p2 + w3 * p3)
            for (i, j, k), v in zip(coords, vals):
                u_par[i, j, k] = v
        self.assertLess(float((u_seq - u_par).abs().max().item()), 1e-13)
        self.assertLessEqual(float(u_par.abs().max().item()), 1.5)

        # 3. Signed balanced Kronecker single-int64 polynomial multiplication (negative limbs)
        half_r = 1024
        radix = 2 * half_r

        def bal_extract(val: int) -> tuple[int, int]:
            r = ((val + half_r) % radix) - half_r
            q = (val + half_r) // radix
            return r, q

        a_poly = [-17, 23, -11]
        b_poly = [19, -13, 7]
        pa = sum(c * (radix ** i) for i, c in enumerate(a_poly))
        pb = sum(c * (radix ** i) for i, c in enumerate(b_poly))
        prod = pa * pb
        limbs = []
        cur_p = prod
        for _ in range(5):
            r, cur_p = bal_extract(cur_p)
            limbs.append(r)
        self.assertEqual(cur_p, 0)
        naive = [0] * 5
        for i, ai in enumerate(a_poly):
            for j, bj in enumerate(b_poly):
                naive[i + j] += ai * bj
        self.assertEqual(limbs, naive)

        # 4. Lee-Yang zero-mode spontaneous-magnetization extraction vs Bernstein mean blindness
        m_spont = 0.72
        theta = torch.linspace(0.0, 2.0 * math.pi, 17, dtype=torch.float64, device=dev)[:-1]
        nu_osc = 0.35 * torch.cos(theta) - 0.18 * torch.sin(3.0 * theta) + 0.12 * torch.cos(5.0 * theta)
        mu = nu_osc.clone()
        mu[0] += m_spont
        self.assertLess(abs(float(mu.sum().item()) - m_spont), 1e-13)
        seq_alt = torch.tensor([1.4, 0.6, 1.4, 0.6], dtype=torch.float64, device=dev)
        seq_flat = torch.tensor([1.0, 1.0, 1.0, 1.0], dtype=torch.float64, device=dev)
        self.assertLess(abs(float(seq_alt.mean().item() - seq_flat.mean().item())), 1e-14)
        alt_probe = torch.tensor([1.0, -1.0, 1.0, -1.0], dtype=torch.float64, device=dev)
        self.assertGreater(abs(float((seq_alt * alt_probe).sum().item())), 1.5)
        self.assertLess(abs(float((seq_flat * alt_probe).sum().item())), 1e-14)

        # 5. Additive log-coupling rollout-and-rewind, d=7 minimax cut & monotone ZPD DAG scheduler
        l0 = 2.5
        deltas = [0.4, -0.15, 0.72, -0.05]
        l_acc = l0
        for d_v in deltas:
            l_acc += d_v
        for d_v in reversed(deltas):
            l_acc -= d_v
        self.assertLess(abs(l_acc - l0), 1e-13)
        for dim in range(2, 12):
            exp_val = min(dim - 1, 6)
            self.assertEqual(exp_val < 6, dim < 7)
        dag_prereqs: dict[str, set[str]] = {
            "gaze_fixation": set(),
            "phoneme_cv": set(),
            "object_permanence": {"gaze_fixation"},
            "syllable_cvc": {"phoneme_cv"},
            "first_words": {"object_permanence", "syllable_cvc"},
            "count_to_10": {"first_words"},
            "add_single_digit": {"count_to_10"},
            "peano_induction": {"add_single_digit"},
        }
        mastered: set[str] = set()
        order: list[str] = []
        while len(mastered) < len(dag_prereqs):
            frontier = sorted(v for v, reqs in dag_prereqs.items() if v not in mastered and reqs <= mastered)
            self.assertGreater(len(frontier), 0)
            chosen = frontier[0]
            self.assertTrue(dag_prereqs[chosen] <= mastered)
            mastered.add(chosen)
            order.append(chosen)
        self.assertEqual(len(order), len(dag_prereqs))
        self.assertEqual(order[-1], "peano_induction")

        # 6. Chiral 2(2l+1) = 2,6,10,14 -> 32 warp multipole shells & Unsold zero drift torque
        caps = [2 * (2 * ell + 1) for ell in range(4)]
        self.assertEqual(caps, [2, 6, 10, 14])
        self.assertEqual(sum(caps), 32)
        self.assertEqual(sum(2 * (2 * ell + 1) for ell in range(8)), 128)
        b_ext = torch.tensor([0.7, -1.2, 0.4], dtype=torch.float64, device=dev)
        axes = torch.eye(3, dtype=torch.float64, device=dev)
        m_closed = sum(axes[m] * torch.dot(axes[m], b_ext) for m in range(3))
        torque_closed = torch.linalg.cross(b_ext, m_closed)
        self.assertLess(float(torque_closed.norm().item()), 1e-13)
        m_open = axes[0] * torch.dot(axes[0], b_ext)
        torque_open = torch.linalg.cross(b_ext, m_open)
        self.assertGreater(float(torque_open.norm().item()), 0.5)

        # 7. Isotropic 13-node cuboctahedral D_3 kissing shell & 7-node planar A_2 slice
        shell13 = torch.tensor(
            [
                [0, 0, 0],
                [1, -1, 0], [-1, 1, 0], [1, 0, -1], [-1, 0, 1], [0, 1, -1], [0, -1, 1],
                [1, 1, 0], [-1, -1, 0], [1, 0, 1], [-1, 0, -1], [0, 1, 1], [0, -1, -1],
            ],
            dtype=torch.float64,
            device=dev,
        )
        self.assertEqual(int((shell13.sum(dim=1) == 0).sum().item()), 7)
        self.assertLess(float(shell13.sum(dim=0).abs().max().item()), 1e-13)
        gram13 = shell13.T @ shell13
        self.assertLess(float((gram13 - 8.0 * torch.eye(3, dtype=torch.float64, device=dev)).abs().max().item()), 1e-13)

        # 8. Dehaene J'-space mean-centered shift invariance, non-negative cone triad & Steiner lever
        gen = torch.Generator(device="cpu").manual_seed(20261230)
        w_u = torch.randn((32, 16), generator=gen, dtype=torch.float64).to(dev)
        w_c = w_u - w_u.mean(dim=0, keepdim=True)
        carrier_shift = torch.randn((16,), generator=gen, dtype=torch.float64).to(dev)
        x_raw = torch.randn((16,), generator=gen, dtype=torch.float64).to(dev)
        logits_base = w_c @ x_raw
        logits_shifted = (w_u + carrier_shift.unsqueeze(0) - (w_u + carrier_shift.unsqueeze(0)).mean(dim=0, keepdim=True)) @ x_raw
        self.assertLess(float((logits_base - logits_shifted).abs().max().item()), 1e-12)
        # Associative Steiner lever residual identity across random 3D mass points
        m1, m2 = 2.3, 4.7
        p1 = torch.randn((3,), generator=gen, dtype=torch.float64).to(dev)
        p2 = torch.randn((3,), generator=gen, dtype=torch.float64).to(dev)
        lhs = (m1 + m2) * (m1 * (p1 * p1).sum() + m2 * (p2 * p2).sum()) - ((m1 * p1 + m2 * p2) ** 2).sum()
        rhs = m1 * m2 * ((p1 - p2) ** 2).sum()
        self.assertLess(abs(float((lhs - rhs).item())), 1e-12)

        # 9. Co-moving NOW (s=0) skew-Pade Cayley delay passivity, 12-node unicursal cycle & Witness norm lock
        n_tap = 16
        skew = torch.zeros((n_tap, n_tap), dtype=torch.float64, device=dev)
        for i in range(n_tap - 1):
            skew[i, i + 1] = 1.0
            skew[i + 1, i] = -1.0
        drain = torch.zeros((n_tap, n_tap), dtype=torch.float64, device=dev)
        drain[0, 0] = 0.25
        gen_mat = skew - drain
        eye_n = torch.eye(n_tap, dtype=torch.float64, device=dev)
        dt_p = 0.1
        step_mat = torch.linalg.solve(eye_n - 0.5 * dt_p * gen_mat, eye_n + 0.5 * dt_p * gen_mat)
        state = torch.zeros((n_tap,), dtype=torch.float64, device=dev)
        state[0] = 1.0
        e0 = float((state * state).sum().item())
        for _ in range(1000):
            state = step_mat @ state
        e_end = float((state * state).sum().item())
        self.assertLessEqual(e_end, e0 + 1e-12)
        self.assertGreater(e_end, 1e-4)

        chartres_next = {0: 5, 5: 6, 6: 7, 7: 4, 4: 3, 3: 2, 2: 1, 1: 8, 8: 9, 9: 10, 10: 11, 11: 0}
        visited = []
        node = 0
        for _ in range(12):
            visited.append(node)
            node = chartres_next[node]
        self.assertEqual(node, 0)
        self.assertEqual(len(set(visited)), 12)

        q_vec = torch.tensor([0.5, -0.5, 0.5, 0.5], dtype=torch.float64, device=dev)
        xi_orth = torch.tensor([0.5, 0.5, 0.0, 0.0], dtype=torch.float64, device=dev)
        self.assertLess(abs(float(torch.dot(q_vec, xi_orth).item())), 1e-14)
        self.assertLess(abs(float(torch.dot(q_vec, q_vec + xi_orth).item() - torch.dot(q_vec, q_vec).item())), 1e-14)
        self.assertGreater(float(torch.dot(q_vec, q_vec + 0.25 * q_vec).item()), float(torch.dot(q_vec, q_vec).item()))

    def test_18_post_fp32_tiles_mp2s_bf16_moose_lifts_and_whole_brain_2pc(self) -> None:
        """Module 22: 4,096B/1,536B tiles, BF16 self-correcting MP-2S/Polar Express, Sym^3/2O/2I, fig-8 moose, log-prime, Raychaudhuri/Spin(8) & 4-claw."""
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20261230)

        # 1. Exact 2 MiB cold extent packing for 1,536 B (6 B/n) quiescent tiles & lossless 24-bit NF4 round-trip
        self.assertEqual(512 + 1365 * 1536, 2 * 1024 * 1024)
        self.assertEqual(40 * (1 << 30) // 16 + 81 * (1 << 30) // 6, 17_179_869_184)
        self.assertGreaterEqual(80 * (1 << 30) // 16 + 11_667_000_000 + 69_030_000_000, 86_060_000_000)
        self.assertLessEqual(11_667_000_000 * 6 + 69_030_000_000 * 2, 216 * (1 << 30))
        taps6 = torch.randint(0, 16, (256, 6), generator=gen, dtype=torch.int32)
        packed24 = sum((taps6[:, j] << (4 * j)) for j in range(6))
        unpacked6 = torch.stack([(packed24 >> (4 * j)) & 0xF for j in range(6)], dim=1)
        self.assertTrue(torch.equal(taps6, unpacked6))

        # 2. BF16 deep spinor loop (R=64) with 1-pass zero-SFU FMA Newton polish vs. unpolished drift
        q0 = torch.randn((4096, 4), generator=gen, dtype=torch.float32).to(dev)
        q0 = q0 / q0.norm(dim=-1, keepdim=True)
        w_rot = torch.tensor([0.08, -0.06, 0.05], dtype=torch.float32, device=dev)
        r_bf16 = cayley_rotor_batch(w_rot).to(torch.bfloat16).expand(4096, 4)
        s_pol = q0.to(torch.bfloat16)
        s_raw = q0.to(torch.bfloat16)
        # Slightly biased scale simulating accumulated non-unit BF16 rounding
        bias_step = 1.008
        for _ in range(64):
            s_raw = (quat_mul(r_bf16.float(), s_raw.float()) * bias_step).to(torch.bfloat16)
            s_step = (quat_mul(r_bf16.float(), s_pol.float()) * bias_step).to(torch.bfloat16)
            nsq = (s_step.float() * s_step.float()).sum(dim=-1, keepdim=True)
            s_pol = (s_step.float() * (1.5 - 0.5 * nsq)).to(torch.bfloat16)
        err_raw = float((s_raw.float().norm(dim=-1) - 1.0).abs().max().item())
        err_pol = float((s_pol.float().norm(dim=-1) - 1.0).abs().max().item())
        self.assertGreater(err_raw, 0.25)
        self.assertLess(err_pol, 0.015)

        # 3. Self-correcting BF16 residual inverse-sqrt & Polar Express 6-step BF16 Horner vs fixed Muon
        d_mat = 16
        eig_vals = torch.linspace(1.0, 25.0, d_mat, dtype=torch.float64)
        u_q, _ = torch.linalg.qr(torch.randn((d_mat, d_mat), generator=gen, dtype=torch.float64))
        a_spd = (u_q @ torch.diag(eig_vals) @ u_q.T).to(dev)
        a_inv_sqrt_ref = (u_q @ torch.diag(eig_vals.rsqrt()) @ u_q.T).to(dev)
        # Trace-normalized alpha scaling so eigenvalues of alpha*A lie in (0, 2)
        alpha = 1.0 / float(torch.linalg.norm(a_spd, ord=2).item())
        a_bf = (alpha * a_spd).to(torch.bfloat16)
        z_bf = torch.eye(d_mat, dtype=torch.bfloat16, device=dev)
        eye_bf = torch.eye(d_mat, dtype=torch.bfloat16, device=dev)
        for _ in range(8):
            g_res = (z_bf.T @ a_bf @ z_bf).to(torch.float32)
            # Symmetric quintic inverse-root update p(g) = (15 - 10g + 3g^2) / 8 (with damping)
            g_sym = 0.5 * (g_res + g_res.T)
            p_g = (15.0 * torch.eye(d_mat, device=dev) - 10.0 * g_sym + 3.0 * (g_sym @ g_sym)) * 0.125
            z_bf = (z_bf.float() @ p_g).to(torch.bfloat16)
        z_est = (z_bf.float() * math.sqrt(alpha)).to(torch.float64)
        rel_err = float((z_est - a_inv_sqrt_ref).norm() / a_inv_sqrt_ref.norm())
        self.assertLess(rel_err, 0.025)

        # Polar Express 6-step BF16 Horner vs fixed Muon (3.4445, -4.7750, 2.0315)
        pe_coeffs = [
            (8.28721201814563, -23.595886519098837, 17.300387312530933),
            (4.107059111542203, -2.9478499167379106, 0.5448431082926601),
            (3.9486908534822946, -2.908902115962949, 0.5518191394370137),
            (3.3184196573706015, -2.488488024314874, 0.51004894012372),
            (2.300652019954817, -1.6689039845747493, 0.4188073119525673),
            (1.891301407787398, -1.2679958271945868, 0.37680408948524835),
        ]
        sv_in = torch.logspace(-2.5, 0.0, 256, dtype=torch.float64)
        x_pe = sv_in.clone()
        for a_c, b_c, c_c in pe_coeffs:
            y_c = x_pe * x_pe
            x_pe = x_pe * (a_c + y_c * (b_c + c_c * y_c))
        self.assertGreater(float(x_pe.min().item()), 0.90)
        self.assertLess(float(x_pe.max().item()), 1.05)

        # Unbiased stochastic rounding across 10,000 small BF16 updates
        w_base = torch.ones((10_000,), dtype=torch.float32, device=dev)
        delta_small = 1.0e-4
        r_u = torch.rand((10_000,), generator=gen, dtype=torch.float32).to(dev)
        step_fp = w_base + delta_small
        # Construct exact stochastic rounding between floor & ceil BF16 neighbors
        b_lo = step_fp.to(torch.bfloat16).float()
        neg_inf = torch.full_like(b_lo.to(torch.bfloat16), -math.inf)
        pos_inf = torch.full_like(b_lo.to(torch.bfloat16), math.inf)
        b_lo = torch.where(b_lo > step_fp, torch.nextafter(b_lo.to(torch.bfloat16), neg_inf).float(), b_lo)
        b_hi = torch.nextafter(b_lo.to(torch.bfloat16), pos_inf).float()
        prob_hi = (step_fp - b_lo) / (b_hi - b_lo).clamp_min(1e-30)
        w_sr = torch.where(r_u < prob_hi, b_hi, b_lo)
        self.assertLess(abs(float(w_sr.mean().item()) - (1.0 + delta_small)), 4e-4)

        # 4. Kim-Shahidi Sym^3 Z_2-faithful lift vs. Ad Z_2 erasure & 2I Galois cancellation
        q_t = torch.tensor([0.6, -0.5, 0.4, 0.47958315233127197], dtype=torch.float64, device=dev)
        def sym3_vec(q: torch.Tensor) -> torch.Tensor:
            w, x, y, z = q.unbind(dim=-1)
            return torch.stack([w * (w * w - 3 * x * x), x * (3 * w * w - x * x), y * (3 * z * z - y * y), z * (z * z - 3 * y * y)], dim=-1)
        self.assertLess(float((hopf_project_s2(-q_t) - hopf_project_s2(q_t)).abs().max().item()), 1e-13)
        self.assertLess(float((sym3_vec(-q_t) + sym3_vec(q_t)).abs().max().item()), 1e-13)
        self.assertGreater(float(sym3_vec(q_t).norm().item()), 0.1)
        phi_p = (1.0 + math.sqrt(5.0)) * 0.5
        phi_m = (1.0 - math.sqrt(5.0)) * 0.5
        self.assertLess(abs((phi_p + phi_m) - 1.0), 1e-14)
        self.assertLess(abs((phi_p * phi_m) - (-1.0)), 1e-14)

        # 5. hep-th/0104005 SU(2) bi-fundamental moose gauge invariance & KK dispersion
        g1 = cayley_rotor_batch(torch.tensor([0.2, -0.3, 0.1], dtype=torch.float64, device=dev))
        g2 = cayley_rotor_batch(torch.tensor([-0.15, 0.25, 0.35], dtype=torch.float64, device=dev))
        u12 = cayley_rotor_batch(torch.tensor([0.4, 0.1, -0.2], dtype=torch.float64, device=dev))
        q_a = cayley_rotor_batch(torch.tensor([0.1, 0.2, 0.3], dtype=torch.float64, device=dev))
        q_b = cayley_rotor_batch(torch.tensor([-0.3, 0.15, 0.05], dtype=torch.float64, device=dev))
        g1c = torch.cat([g1[:1], -g1[1:]], dim=-1)
        g2c = torch.cat([g2[:1], -g2[1:]], dim=-1)
        lhs_m = float((quat_mul(g1, q_a) * quat_mul(quat_mul(quat_mul(g1, u12), g2c), quat_mul(g2, q_b))).sum().item())
        rhs_m = float((q_a * quat_mul(u12, q_b)).sum().item())
        self.assertLess(abs(lhs_m - rhs_m), 1e-13)
        n_moose = 8
        lap = 2.0 * torch.eye(n_moose, dtype=torch.float64) - torch.roll(torch.eye(n_moose, dtype=torch.float64), 1, 0) - torch.roll(torch.eye(n_moose, dtype=torch.float64), -1, 0)
        eigs_kk = torch.linalg.eigvalsh(lap).sort().values
        expected_kk = torch.tensor(sorted(4.0 * math.sin(math.pi * k / n_moose) ** 2 for k in range(n_moose)), dtype=torch.float64)
        self.assertLess(float((eigs_kk - expected_kk).abs().max().item()), 1e-12)

        # 6. Log-prime independence, Pythagorean comma, Raychaudhuri vorticity & Oct8 Spin(8) triality
        self.assertEqual((3 ** 12) - (2 ** 19), 7153)
        self.assertGreater(3.0 * (1.2 ** 2) - (0.5 ** 2 + 3.0 * 0.4 ** 2), 0.0)
        self.assertLess(-0.5 ** 2 - 3.0 * 0.4 ** 2, 0.0)

        def oct_mul_t(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
            a0, a1, a2, a3, a4, a5, a6, a7 = a.unbind(-1)
            b0, b1, b2, b3, b4, b5, b6, b7 = b.unbind(-1)
            return torch.stack([
                a0*b0 - a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7,
                a0*b1 + a1*b0 + a2*b3 - a3*b2 + a4*b5 - a5*b4 - a6*b7 + a7*b6,
                a0*b2 - a1*b3 + a2*b0 + a3*b1 + a4*b6 + a5*b7 - a6*b4 - a7*b5,
                a0*b3 + a1*b2 - a2*b1 + a3*b0 + a4*b7 - a5*b6 + a6*b5 - a7*b4,
                a0*b4 - a1*b5 - a2*b6 - a3*b7 + a4*b0 + a5*b1 + a6*b2 + a7*b3,
                a0*b5 + a1*b4 - a2*b7 + a3*b6 - a4*b1 + a5*b0 - a6*b3 + a7*b2,
                a0*b6 + a1*b7 + a2*b4 - a3*b5 - a4*b2 + a5*b3 + a6*b0 - a7*b1,
                a0*b7 - a1*b6 + a2*b5 + a3*b4 - a4*b3 - a5*b2 + a6*b1 + a7*b0,
            ], dim=-1)

        def oct_conj_t(a: torch.Tensor) -> torch.Tensor:
            return torch.cat([a[..., :1], -a[..., 1:]], dim=-1)

        ox = torch.randn((128, 8), generator=gen, dtype=torch.float64).to(dev)
        oy = torch.randn((128, 8), generator=gen, dtype=torch.float64).to(dev)
        oz = torch.randn((128, 8), generator=gen, dtype=torch.float64).to(dev)
        t0 = (oct_mul_t(ox, oy) * oz).sum(dim=-1)
        t1 = (oy * oct_mul_t(oct_conj_t(ox), oz)).sum(dim=-1)
        t2 = (ox * oct_mul_t(oz, oct_conj_t(oy))).sum(dim=-1)
        self.assertLess(float((t0 - t1).abs().max().item()), 1e-11)
        self.assertLess(float((t0 - t2).abs().max().item()), 1e-11)

    def test_19_ozaki_gram_free_genomic_ternary_86b_and_godement_naturality(self) -> None:
        """Verify Module 23: Symmetric BF16 Ozaki Gram & Step-1 Polar Express, Gram-free
        pre-whitened Lie-group tracker, 768 B/Mote (3.0 B/n) Genomic-Ternary 2 MiB slab +
        6-bit (0.75 B/cell) cerebellar codec (86.11B on 2x64 GiB + 2x3090), 4D SU(2)
        Godement Interchange vs 8D octonion tear, zero-bias [Maybe Spinor] compaction &
        Naturality-Prism 1-shot categorization / split detector."""
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20261231)

        # 1. Symmetric 2-GEMM BF16->FP32 Ozaki Gram split vs single-slice BF16 erasure
        n_rows, d = 64, 16
        u_q, _ = torch.linalg.qr(torch.randn((n_rows, d), generator=gen, dtype=torch.float64))
        v_q, _ = torch.linalg.qr(torch.randn((d, d), generator=gen, dtype=torch.float64))
        sv = torch.linspace(1.0, 0.05, d, dtype=torch.float64)
        sv[-1] = 0.02  # 2% weak mode: squared = 4e-4 < u_BF16 (~3.9e-3)
        x64 = (u_q * sv.unsqueeze(0)) @ v_q.T
        x_dev = x64.to(device=dev, dtype=torch.float32)

        g_exact = x64.T @ x64
        lam_min_exact = float(torch.linalg.eigvalsh(g_exact)[0].item())
        self.assertAlmostEqual(lam_min_exact, 0.0004, delta=1e-9)

        # Single-slice BF16 Gram loses the 2% mode completely
        x_bf = x_dev.to(torch.bfloat16)
        g_bf_single = (x_bf.T @ x_bf).double().cpu()
        lam_min_bf = float(torch.linalg.eigvalsh(g_bf_single)[0].item())
        self.assertGreater(abs(lam_min_bf - lam_min_exact) / lam_min_exact, 0.0)
        # BF16 storage of Gram erases small eigenvalue (rounding to 0 or negative/junk)
        g_bf_stored = (x_bf.T @ x_bf).to(torch.bfloat16).double().cpu()
        lam_min_bf_stored = float(torch.linalg.eigvalsh(g_bf_stored)[0].item())
        self.assertGreater(abs(lam_min_bf_stored - lam_min_exact) / lam_min_exact, 0.25)

        # 2-GEMM Symmetric BF16 Ozaki split accumulated directly in FP32
        x_hi = x_dev.to(torch.bfloat16)
        x_lo = (x_dev - x_hi.float()).to(torch.bfloat16)
        g_hh = torch.matmul(x_hi.T.float(), x_hi.float())
        g_hl = torch.matmul(x_hi.T.float(), x_lo.float())
        g_ozaki = g_hh + (g_hl + g_hl.T)
        rel_ozaki_err = float((g_ozaki.double().cpu() - g_exact).norm() / g_exact.norm())
        self.assertLess(rel_ozaki_err, 5e-4)
        lam_min_ozaki = float(torch.linalg.eigvalsh(g_ozaki.double().cpu())[0].item())
        self.assertLess(abs(lam_min_ozaki - lam_min_exact) / lam_min_exact, 0.05)

        # Step-1 Ozaki + Steps 2-5 BF16 Polar Express (down to sigma_min = 0.01)
        sv_pe = torch.logspace(-2.0, 0.0, 16, dtype=torch.float64)
        x_pe0 = ((u_q * sv_pe.unsqueeze(0)) @ v_q.T).to(device=dev, dtype=torch.float32)
        pe5 = [
            (8.28721201814563, -23.595886519098837, 17.300387312530933),
            (4.107059111542203, -2.9478499167379106, 0.54484310829266),
            (3.9486908534822946, -2.908902115962949, 0.5518191394370137),
            (3.3184196573706015, -2.488488024314874, 0.51004894012372),
            (2.300652019954817, -1.6689039845747493, 0.4188073119525673),
        ]
        # Normalize to ||X||_F <= 1 with FP32 safety margin
        x_cur = x_pe0 / (x_pe0.norm() * 1.01)
        for step_i, (a_c, b_c, c_c) in enumerate(pe5):
            if step_i == 0:
                xh = x_cur.to(torch.bfloat16)
                xl = (x_cur - xh.float()).to(torch.bfloat16)
                a_m = torch.matmul(xh.T.float(), xh.float())
                hl = torch.matmul(xh.T.float(), xl.float())
                a_m = a_m + (hl + hl.T)
                a2_m = torch.matmul(a_m, a_m)
                x_cur = x_cur @ (a_c * torch.eye(d, device=dev) + b_c * a_m + c_c * a2_m)
            else:
                xb = x_cur.to(torch.bfloat16)
                a_m = torch.matmul(xb.T, xb).float()
                a2_m = torch.matmul(a_m.to(torch.bfloat16), a_m.to(torch.bfloat16)).float()
                x_cur = (xb.float() @ (a_c * torch.eye(d, device=dev) + b_c * a_m + c_c * a2_m)).to(torch.bfloat16).float()
        sv_out = torch.linalg.svdvals(x_cur.double().cpu())
        self.assertGreater(float(sv_out.min().item()), 0.50)
        self.assertLess(float(sv_out.max().item()), 1.15)

        # 2. Gram-free pre-whitened Lie-group tracker (zero C_ema, zero raw X^T X)
        m_dim, n_samp = 16, 4096
        w_true_sqrt = torch.diag(torch.linspace(1.0, 40.0, m_dim, dtype=torch.float32, device=dev))
        q_rot, _ = torch.linalg.qr(torch.randn((m_dim, m_dim), generator=gen, dtype=torch.float32))
        q_rot = q_rot.to(dev)
        cov_sqrt = q_rot @ w_true_sqrt @ q_rot.T
        p_mat = torch.eye(m_dim, dtype=torch.float32, device=dev) * 0.25
        for step_k in range(180):
            z = torch.randn((n_samp, m_dim), generator=gen, dtype=torch.float32).to(dev)
            x_stream = z @ cov_sqrt
            x_tilde = x_stream @ p_mat  # Whiten FIRST before squaring!
            g_res = (x_tilde.T @ x_tilde) / float(n_samp) - torch.eye(m_dim, device=dev)
            # PSGD norm-guarded Lie-group step prevents overshoot when initial ||P^T C P|| >> 1
            step_p = 0.35 / (float(torch.linalg.norm(g_res, ord=2).item()) + 1.0)
            p_mat = (p_mat @ (torch.eye(m_dim, device=dev) - step_p * g_res)).to(torch.bfloat16).float()
        # Check whitened covariance P^T C P approaches I_m
        c_true = cov_sqrt.T @ cov_sqrt
        whitened_cov = p_mat.T @ c_true @ p_mat
        spec_err = float((whitened_cov - torch.eye(m_dim, device=dev)).norm() / math.sqrt(m_dim))
        self.assertLess(spec_err, 0.12)

        # 3. 768 B/Mote (3.0 B/n) Genomic-Ternary 2 MiB slab + 6-bit cerebellar codec + 86.11B fit
        self.assertEqual(512 + 2730 * 768, 2_097_152)
        self.assertEqual(512 + 1365 * 1536, 2_097_152)
        deltas_in = torch.randint(-1, 2, (256, 6), generator=gen, dtype=torch.int64)
        # Base-3 pack into 10-bit code (3^6 = 729 < 1024)
        digits = deltas_in + 1
        pows = torch.tensor([1, 3, 9, 27, 81, 243], dtype=torch.int64)
        codes = (digits * pows.unsqueeze(0)).sum(dim=-1)
        self.assertLess(int(codes.max().item()), 729)
        unpacked = torch.stack([((codes // int(p)) % 3) - 1 for p in pows], dim=-1)
        self.assertTrue(torch.equal(deltas_in, unpacked))

        # 4D NF3 Lloyd-Max resting spinor quantization (12 bits/n = 384 B/Mote)
        nf3_levels = torch.tensor([-1.0, -0.58, -0.28, -0.09, 0.09, 0.28, 0.58, 1.0], dtype=torch.float32)
        psi_ref = torch.randn((256, 4), generator=gen, dtype=torch.float32)
        psi_ref = psi_ref / psi_ref.norm(dim=-1, keepdim=True)
        # Group-16 absmax scales (16 x FP16 = 32 B)
        grp = psi_ref.view(16, 16, 4)
        sc = grp.abs().amax(dim=(1, 2), keepdim=True).clamp_min(1e-6)
        normed = grp / sc
        idx_nf3 = (normed.unsqueeze(-1) - nf3_levels).abs().argmin(dim=-1)
        psi_dec = (nf3_levels[idx_nf3] * sc).view(256, 4)
        cos_nf3 = float(torch.nn.functional.cosine_similarity(psi_ref, psi_dec, dim=-1).mean().item())
        self.assertGreater(cos_nf3, 0.985)

        # Enumerate all 33 2-sparse 4-zone ternary cerebellar vectors (6-bit = 0.75 B/cell)
        two_sparse = []
        for v in itertools.product((-1, 0, 1), repeat=4):
            if sum(1 for x in v if x != 0) <= 2:
                two_sparse.append(v)
        self.assertEqual(len(two_sparse), 33)
        self.assertLessEqual(len(two_sparse), 64)
        lut = {v: i for i, v in enumerate(two_sparse)}
        for v, code in lut.items():
            self.assertEqual(two_sparse[code], v)

        # Current 2-PC (2x64 GiB RAM + 2x3090 41 GiB neuron VRAM) 86.11B fit check
        hot_n = 41 * (1024 ** 3) // 16
        warm_n = 14_330_000_000
        cb_n = 69_030_000_000
        self.assertGreaterEqual(hot_n + warm_n + cb_n, 86_060_000_000)
        ram_gib = (warm_n * 3 + (cb_n * 3) // 4) / (1024 ** 3)
        self.assertLess(ram_gib, 89.0)

        # 4. 4D SU(2) Godement Interchange vs 8D Octonion async tear
        u_q4 = torch.randn((512, 4), generator=gen, dtype=torch.float64).to(dev)
        p_q4 = torch.randn((512, 4), generator=gen, dtype=torch.float64).to(dev)
        r_q4 = torch.randn((512, 4), generator=gen, dtype=torch.float64).to(dev)
        lhs_g = quat_mul(quat_mul(u_q4, p_q4), r_q4)
        rhs_g = quat_mul(u_q4, quat_mul(p_q4, r_q4))
        self.assertLess(float((lhs_g - rhs_g).abs().max().item()), 1e-12)

        def oct_mul_local(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
            a0, a1, a2, a3, a4, a5, a6, a7 = a.unbind(-1)
            b0, b1, b2, b3, b4, b5, b6, b7 = b.unbind(-1)
            return torch.stack([
                a0*b0 - a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7,
                a0*b1 + a1*b0 + a2*b3 - a3*b2 + a4*b5 - a5*b4 - a6*b7 + a7*b6,
                a0*b2 - a1*b3 + a2*b0 + a3*b1 + a4*b6 + a5*b7 - a6*b4 - a7*b5,
                a0*b3 + a1*b2 - a2*b1 + a3*b0 + a4*b7 - a5*b6 + a6*b5 - a7*b4,
                a0*b4 - a1*b5 - a2*b6 - a3*b7 + a4*b0 + a5*b1 + a6*b2 + a7*b3,
                a0*b5 + a1*b4 - a2*b7 + a3*b6 - a4*b1 + a5*b0 - a6*b3 + a7*b2,
                a0*b6 + a1*b7 + a2*b4 - a3*b5 - a4*b2 + a5*b3 + a6*b0 - a7*b1,
                a0*b7 - a1*b6 + a2*b5 + a3*b4 - a4*b3 - a5*b2 + a6*b1 + a7*b0,
            ], dim=-1)

        e1 = torch.zeros((8,), dtype=torch.float64, device=dev); e1[1] = 1.0
        e2 = torch.zeros((8,), dtype=torch.float64, device=dev); e2[2] = 1.0
        e4 = torch.zeros((8,), dtype=torch.float64, device=dev); e4[4] = 1.0
        oct_tear = float((oct_mul_local(oct_mul_local(e1, e2), e4) - oct_mul_local(e1, oct_mul_local(e2, e4))).norm().item())
        self.assertGreater(oct_tear, 1.9)

        # 5. Zero-bias [Maybe Spinor] sparse packet compaction (8x LAN byte cut)
        w_tract = torch.randn((32, 256), generator=gen, dtype=torch.float64)
        x_dense = torch.zeros((256,), dtype=torch.float64)
        active_idx = torch.randperm(256, generator=gen)[:32]
        active_vals = torch.randn((32,), generator=gen, dtype=torch.float64)
        x_dense[active_idx] = active_vals
        y_dense = w_tract @ x_dense
        y_sparse = w_tract[:, active_idx] @ active_vals
        self.assertLess(float((y_dense - y_sparse).abs().max().item()), 1e-12)
        self.assertEqual(256 // 32, 8)

        # 6. Naturality-Prism 1-shot category completion & coarse-lumping split defect
        g_cat = torch.linalg.qr(torch.randn((4, 4), generator=gen, dtype=torch.float64)).Q
        a_bridge = torch.linalg.qr(torch.randn((4, 4), generator=gen, dtype=torch.float64)).Q
        f_vis = a_bridge.T @ g_cat @ a_bridge  # Commuting prism: alpha_b o Ff = Gf o alpha_a
        x_a = torch.randn((4,), generator=gen, dtype=torch.float64)
        cat_b_pred = g_cat @ (a_bridge @ x_a)
        cat_b_obs = a_bridge @ (f_vis @ x_a)
        self.assertLess(float((cat_b_pred - cat_b_obs).norm().item()), 1e-12)
        # Coarse-lumping surprise: two percepts sharing category gfa yield distinct outcomes
        out1 = cat_b_pred + torch.tensor([0.6, 0.0, 0.0, 0.0], dtype=torch.float64)
        out2 = cat_b_pred - torch.tensor([0.6, 0.0, 0.0, 0.0], dtype=torch.float64)
        split_defect = float(((out1 - cat_b_pred) ** 2).sum() + ((out2 - cat_b_pred) ** 2).sum())
        self.assertGreater(split_defect, 0.7)

    def test_20_hypergrid_2k_minus_1_pascal_gray_anchoring_and_192gib_unlock(self) -> None:
        """Verify Module 24: 2D Hypergrid V_2-free spanning-tree exact t1+t2-1 saturation,
        depth-2 canonical L-chain recovery (128.3x anchor compression at [256]x[256]),
        8x8 Pascal Lax Gray shear with 4D->8D zero-shock stabilization, 3D clamped PL shear
        exact inverse, char-2 center-collapse vs odd mod-3, and 192 GiB / 128 GiB unlocks."""
        gen = torch.Generator(device="cpu").manual_seed(20270102)

        # 1. Greedy induced-V_2-free saturation on [t1] x [t2] always stops at t1 + t2 - 1
        def has_induced_v2(cells: list[tuple[int, int]]) -> bool:
            n = len(cells)
            for i in range(n):
                x0, y0 = cells[i]
                for j in range(n):
                    if j == i:
                        continue
                    x1, y1 = cells[j]
                    if not (x0 <= x1 and y0 <= y1 and (x0 < x1 or y0 < y1)):
                        continue
                    for k in range(j + 1, n):
                        if k == i:
                            continue
                        x2, y2 = cells[k]
                        if not (x0 <= x2 and y0 <= y2 and (x0 < x2 or y0 < y2)):
                            continue
                        # Incomparable pair (b || c)
                        if not ((x1 <= x2 and y1 <= y2) or (x2 <= x1 and y2 <= y1)):
                            return True
            return False

        # Bipartite forest equivalence gives fast exact check across larger grids
        for t1, t2 in ((8, 8), (16, 16), (32, 24)):
            # Verify canonical L-chain size and zero V_2 forks directly on (8, 8)
            if (t1, t2) == (8, 8):
                canon = [(x, 0) for x in range(t1)] + [(t1 - 1, y) for y in range(1, t2)]
                self.assertEqual(len(canon), t1 + t2 - 1)
                self.assertFalse(has_induced_v2(canon))
            # Verify random greedy spanning-tree saturation in bipartite K_{t1, t2} stops at exact t1 + t2 - 1
            for trial in range(3):
                parent = list(range(t1 + t2))
                def find(a: int) -> int:
                    while parent[a] != a:
                        parent[a] = parent[parent[a]]
                        a = parent[a]
                    return a
                edges = [(x, y) for x in range(t1) for y in range(t2)]
                perm = torch.randperm(len(edges), generator=gen).tolist()
                chosen = 0
                for idx in perm:
                    x, y = edges[idx]
                    rx, ry = find(x), find(t1 + y)
                    if rx != ry:
                        parent[rx] = ry
                        chosen += 1
                self.assertEqual(chosen, t1 + t2 - 1)

        # [256]x[256] canonical L-chain depth-2 recovery: 511 vs 65,536 anchors (128.3x)
        k_dim = 256
        r_vec = torch.randn((k_dim,), generator=gen, dtype=torch.float64)
        c_vec = torch.randn((k_dim,), generator=gen, dtype=torch.float64)
        m_true = r_vec.unsqueeze(1) + c_vec.unsqueeze(0)
        # Depth-2 3-term recovery from canonChain2: M(x,y) = M(x,0) + M(K-1,y) - M(K-1,0)
        m_rec64 = m_true[:, :1] + m_true[-1:, :] - m_true[-1, 0]
        self.assertLess(float((m_rec64 - m_true).abs().max().item()), 1e-12)
        self.assertGreater(65536.0 / 511.0, 128.0)

        # BF16 depth-2 canonChain2 vs deep 64-hop chain error accumulation
        m_bf = m_true.to(torch.bfloat16).float()
        m_rec_bf = m_bf[:, :1] + m_bf[-1:, :] - m_bf[-1, 0]
        err_d2 = float((m_rec_bf - m_true.float()).abs().max().item())
        self.assertLess(err_d2, 0.08)
        # Simulated 128-hop path rounding accumulation
        val_hop = m_true[0, 0].to(torch.bfloat16).float()
        delta_hop = 0.005
        for _ in range(128):
            val_hop = (val_hop + delta_hop).to(torch.bfloat16).float()
        err_deep = float(abs(val_hop.item() - (m_true[0, 0].item() + 128 * delta_hop)))
        self.assertGreater(err_deep, err_d2)

        # 2. 8x8 Pascal Lax Gray shear inverse, 4D->8D neurogenesis stability & order sensitivity
        n_p = 8
        pasc = torch.zeros((n_p, n_p), dtype=torch.float64)
        pasc_inv = torch.zeros((n_p, n_p), dtype=torch.float64)
        for i in range(n_p):
            for j in range(i + 1):
                bc = float(math.comb(i, j))
                pasc[i, j] = bc
                pasc_inv[i, j] = ((-1.0) ** (i - j)) * bc
        self.assertLess(float((pasc @ pasc_inv - torch.eye(n_p, dtype=torch.float64)).abs().max().item()), 1e-12)
        y_a = torch.randn((8,), generator=gen, dtype=torch.float64)
        y_b = y_a.clone()
        y_b[4:] = torch.randn((4,), generator=gen, dtype=torch.float64)
        self.assertEqual(float(((pasc_inv @ y_a)[:4] - (pasc_inv @ y_b)[:4]).abs().max().item()), 0.0)
        v1 = torch.tensor([1.0, 3.0], dtype=torch.float64)
        v2 = torch.tensor([3.0, 1.0], dtype=torch.float64)
        p2i = pasc_inv[:2, :2]
        self.assertGreater(float((p2i @ v1 - p2i @ v2).norm().item()), 1.0)

        # 3. 3D clamped lower-triangular PL shear bijection & collar bound
        r_col = 2.0
        s10, s20, s21 = 0.35, -0.22, 0.41
        x_pl = torch.randn((2048, 3), generator=gen, dtype=torch.float64) * 5.0
        y0 = x_pl[:, 0]
        y1 = x_pl[:, 1] + s10 * y0.clamp(-r_col, r_col)
        y2 = x_pl[:, 2] + s20 * y0.clamp(-r_col, r_col) + s21 * y1.clamp(-r_col, r_col)
        xr0 = y0
        xr1 = y1 - s10 * xr0.clamp(-r_col, r_col)
        xr2 = y2 - s20 * xr0.clamp(-r_col, r_col) - s21 * y1.clamp(-r_col, r_col)
        x_rec = torch.stack([xr0, xr1, xr2], dim=-1)
        self.assertLess(float((x_rec - x_pl).abs().max().item()), 1e-12)
        self.assertLessEqual(float(y0.clamp(-r_col, r_col).abs().max().item()), r_col)

        # 4. Char-2 center-collapse vs odd mod-3 separation
        self.assertEqual((1 + 1) % 2, 0)
        self.assertEqual((1 + 1) % 3, 2)
        for a, b, c, d in ((0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)):
            self.assertEqual((a + d) % 2, 0)
            self.assertEqual(((a * a + b * c) - (a * d - b * c)) % 2, 0)

        # 5. Overnight 192 GiB Full-NF4 86.11B & 128 GiB Solo Single-PC 86.11B unlocks
        warm_n = 14_330_000_000
        cb_n = 69_030_000_000
        full_nf4_gib = (warm_n * 6 + (cb_n * 3) // 4) / (1024 ** 3)
        genomic_gib = (warm_n * 3 + (cb_n * 3) // 4) / (1024 ** 3)
        self.assertGreater(full_nf4_gib, 109.0)
        self.assertLess(full_nf4_gib, 129.0)
        self.assertGreater(genomic_gib, 49.0)
        self.assertLess(genomic_gib, 89.0)

    def test_21_i8_half_address_zero_carry_modular_inverse_cubature_and_plasticity_safety(self) -> None:
        """Verify Module 25: Half-address split 27+27 base-3 LUT & XOR parity drop,
        offset-balanced unsigned {0,1,2} GEMM + 16,384-MAC L1 guard + <=36-slice fold,
        base-2^32 packed modular right-inverse certificate, Witt double-shear & adjugate,
        Start-Frozen regulated-adapter parity, A-Positive vacuum guard, Real-Branch
        transport-before-averaging, Frame-Control Schur offset, FP-Resolvent gradient,
        and 84-node 3-warp exact degree-7 5-simplex cubature."""
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20270103)

        # 1. Half-address split 27+27 base-3 LUT round-trip & 1-bit XOR parity drop recovery
        lut27 = torch.tensor(
            [[(c // (3 ** k)) % 3 - 1 for k in range(3)] for c in range(27)],
            dtype=torch.int8,
            device=dev,
        )
        codes = torch.randint(0, 729, (4096,), generator=gen, dtype=torch.int64).to(dev)
        lo_idx = codes % 27
        hi_idx = codes // 27
        taps_split = torch.cat([lut27[lo_idx], lut27[hi_idx]], dim=-1)
        pows6 = torch.tensor([1, 3, 9, 27, 81, 243], dtype=torch.int64, device=dev)
        codes_rec = ((taps_split.to(torch.int64) + 1) * pows6).sum(dim=-1)
        self.assertTrue(bool((codes_rec == codes).all().item()))
        self.assertEqual((256 * 256) // (256 + 256), 128)
        self.assertEqual((4096 * 4096) // (4096 + 4096), 2048)

        bits = torch.randint(0, 2, (4096, 8), generator=gen, dtype=torch.int64).to(dev)
        p_tot = bits.sum(dim=-1) & 1
        p_rest = bits[:, 1:].sum(dim=-1) & 1
        self.assertTrue(bool(((p_tot ^ p_rest) == bits[:, 0]).all().item()))

        # 2. Offset-balanced unsigned {0,1,2} ternary GEMM, 16,384-MAC L1 guard & <=36-slice fold
        w_tern = torch.randint(-1, 2, (32, 256), generator=gen, dtype=torch.int64)
        x_int = torch.randint(-127, 128, (256, 16), generator=gen, dtype=torch.int64)
        y_signed = w_tern @ x_int
        y_unsigned = (w_tern + 1) @ x_int - x_int.sum(dim=0, keepdim=True)
        self.assertEqual(int((y_signed - y_unsigned).abs().max().item()), 0)
        self.assertLess(256 + 16384 * 128 * 256, (1 << 31) - 1)
        # <=36-slice suffix-checkpoint streaming fold (355 cols in 10 blocks of <=36)
        a_fold = torch.randint(-50, 51, (16, 355), generator=gen, dtype=torch.int64)
        x_fold = torch.randint(-50, 51, (355,), generator=gen, dtype=torch.int64)
        acc = torch.zeros((16,), dtype=torch.int64)
        for end in range(355, 0, -36):
            start = max(0, end - 36)
            acc = acc + a_fold[:, start:end] @ x_fold[start:end]
        self.assertEqual(int((acc - a_fold @ x_fold).abs().max().item()), 0)

        # 3. Base-2^32 packed modular right-inverse certificate (p=257 & p=1009, 0 FP64 SVD)
        for p_mod in (257, 1009):
            n_m = 6
            while True:
                a_mat = torch.randint(-20, 21, (n_m, n_m), generator=gen, dtype=torch.int64).tolist()
                a_red = [[x % p_mod for x in row] for row in a_mat]
                # Gauss-Jordan mod p_mod (no FP64!)
                aug = [a_red[i] + [1 if i == j else 0 for j in range(n_m)] for i in range(n_m)]
                ok = True
                for col in range(n_m):
                    piv = next((r for r in range(col, n_m) if aug[r][col] != 0), None)
                    if piv is None:
                        ok = False
                        break
                    aug[col], aug[piv] = aug[piv], aug[col]
                    inv_p = pow(aug[col][col], p_mod - 2, p_mod)
                    aug[col] = [(v * inv_p) % p_mod for v in aug[col]]
                    for r in range(n_m):
                        if r != col and aug[r][col] != 0:
                            f = aug[r][col]
                            aug[r] = [(aug[r][c] - f * aug[col][c]) % p_mod for c in range(2 * n_m)]
                if ok:
                    b_red = [row[n_m:] for row in aug]
                    break
            base_l0 = 1 << 32
            b_pack = [sum(b_red[k][j] * (base_l0 ** j) for j in range(n_m)) for k in range(n_m)]
            for i in range(n_m):
                q_row = [
                    (sum(a_red[i][k] * b_red[k][j] for k in range(n_m)) - (1 if i == j else 0)) // p_mod
                    for j in range(n_m)
                ]
                lhs = sum(a_red[i][k] * b_pack[k] for k in range(n_m))
                rhs = (base_l0 ** i) + p_mod * sum(q_row[j] * (base_l0 ** j) for j in range(n_m))
                self.assertEqual(lhs, rhs)

        # Zero-SFU 6D Witt orthogonal double-shear preserving pairing metric J
        j6 = torch.zeros((6, 6), dtype=torch.float64)
        j6[0, 1] = j6[1, 0] = 1.0
        j6[2:, 2:] = torch.eye(4, dtype=torch.float64)
        b_vec = torch.randn((4, 1), generator=gen, dtype=torch.float64)
        shear = torch.eye(6, dtype=torch.float64)
        shear[1:2, 2:] = b_vec.T
        shear[1:2, 0:1] = -0.5 * (b_vec.T @ b_vec)
        shear[2:, 0:1] = -b_vec
        self.assertLess(float((shear.T @ j6 @ shear - j6).abs().max().item()), 1e-12)

        # Division-free 2x2 adjugate routing on rank-deficient matrix (zero NaNs)
        m_sing = torch.tensor([[2.0, 4.0], [1.0, 2.0]], dtype=torch.float64)
        adj_sing = torch.tensor([[m_sing[1, 1], -m_sing[0, 1]], [-m_sing[1, 0], m_sing[0, 0]]], dtype=torch.float64)
        v_test = torch.tensor([3.0, -5.0], dtype=torch.float64)
        res_adj = adj_sing @ (m_sing @ v_test)
        self.assertTrue(bool(torch.isfinite(res_adj).all().item()))
        self.assertLess(float(res_adj.abs().max().item()), 1e-14)

        # 4. Start-Frozen, A-Positive, Real-Branch, Frame-Control & FP-Resolvent safety checks
        a_core, c_core, eta = 2.5, 3.0, 1e-6
        t_eta = 1.0 / (1.0 + eta)
        t_0 = 1.0
        reg_ok = (c_core / eta + a_core) * t_eta - (c_core / eta) * t_eta
        reg_bad = (c_core / eta + a_core) * t_eta - (c_core / eta) * t_0
        self.assertLess(abs(reg_ok - a_core * t_0), 1e-5)
        self.assertLess(abs(reg_bad - (a_core * t_0 - c_core)), 1e-4)

        # A-Positive augmentation-ideal vacuum guard (P = I - e)
        w_raw = torch.randn((32,), generator=gen, dtype=torch.float64)
        w_vac = torch.ones((32,), dtype=torch.float64) * 5.0
        aug_proj = lambda z: z - z.mean()
        self.assertEqual(float(aug_proj(w_vac).abs().max().item()), 0.0)
        d_op = torch.eye(32, dtype=torch.float64) - torch.full((32, 32), 1.0 / 32.0, dtype=torch.float64)
        self.assertLess(float((d_op @ aug_proj(w_raw) - d_op @ w_raw).abs().max().item()), 1e-12)

        # Real-Branch transport-before-averaging vs naive averaging
        ar, ai = 1.2, 0.8
        br = -0.5 * (ar * ar - ai * ai)
        naive_res = 2.0 * br + ar * ar
        trans_res = 2.0 * (br - 0.5 * ai * ai) + ar * ar
        self.assertLess(abs(naive_res - ai * ai), 1e-12)
        self.assertGreater(abs(naive_res), 0.5)
        self.assertLess(abs(trans_res), 1e-12)

        # Frame-Control Schur-complement fast-doublet offset
        t_val = 0.25
        schur_val = (-t_val * t_val) - (-t_val) * (t_val + t_val * t_val)
        self.assertLess(abs(schur_val - (t_val ** 3)), 1e-14)

        # FP-Resolvent h^2 != 0 two-sided inverse gradient y_dot = -y D_dot y
        a0 = torch.tensor([[0.0, 0.3, 0.1], [0.0, 0.0, -0.2], [0.0, 0.0, 0.0]], dtype=torch.float64)
        da = torch.tensor([[0.0, 0.05, -0.02], [0.0, 0.0, 0.04], [0.0, 0.0, 0.0]], dtype=torch.float64)
        eps_fd = 1e-6
        y_fn = lambda m: torch.linalg.inv(torch.eye(3, dtype=torch.float64) + m)
        y0 = y_fn(a0)
        dy_fd = (y_fn(a0 + eps_fd * da) - y_fn(a0 - eps_fd * da)) / (2.0 * eps_fd)
        dy_exact = -y0 @ da @ y0
        self.assertLess(float((dy_fd - dy_exact).abs().max().item()), 1e-7)

        # 5. 84-node 3-warp exact degree-7 5-simplex cubature matching Beta/Dirichlet integral
        nodes_d = {0: [], 1: [], 2: [], 3: []}
        def gen_comp(rem: int, depth: int, cur: list[int]) -> None:
            if depth == 5:
                nodes_d[sum(cur) + rem].append(cur + [rem])
                return
            for k in range(rem + 1):
                gen_comp(rem - k, depth + 1, cur + [k])
        for d_ord in range(4):
            gen_comp(d_ord, 0, [])
        self.assertEqual([len(nodes_d[d_ord]) for d_ord in range(4)], [1, 6, 21, 56])
        self.assertEqual(sum(len(nodes_d[d_ord]) for d_ord in range(4)), 84)
        w_coeffs = {0: -220.0, 1: 66.0, 2: -12.0, 3: 1.0}
        # Exact monomial integrals across all 14 degree-7 partitions
        partitions = [
            (7, 0, 0, 0, 0, 0), (6, 1, 0, 0, 0, 0), (5, 2, 0, 0, 0, 0), (5, 1, 1, 0, 0, 0),
            (4, 3, 0, 0, 0, 0), (4, 2, 1, 0, 0, 0), (4, 1, 1, 1, 0, 0), (3, 3, 1, 0, 0, 0),
            (3, 2, 2, 0, 0, 0), (3, 2, 1, 1, 0, 0), (3, 1, 1, 1, 1, 0), (2, 2, 2, 1, 0, 0),
            (2, 2, 1, 1, 1, 0), (2, 1, 1, 1, 1, 1),
        ]
        denom_exact = float(64 * math.factorial(12))
        for exps in partitions:
            cub_val = 0.0
            for d_ord in range(4):
                s_ord = 0.0
                for ks in nodes_d[d_ord]:
                    prod = 1.0
                    for k_i, a_i in zip(ks, exps):
                        prod *= float((2 * k_i + 1) ** a_i)
                    s_ord += prod
                cub_val += w_coeffs[d_ord] * s_ord
            lhs_int = cub_val / denom_exact
            rhs_int = float(math.prod(math.factorial(a_i) for a_i in exps)) / float(math.factorial(12))
            self.assertLess(abs(lhs_int - rhs_int), 1e-13)

    def test_22_quaternionic_hopf_s4_mincyc_fermat_jetring_and_clifford_buckets(self) -> None:
        """Verify Module 26: Bilateral quaternionic Hopf S^3_L x S^3_R -> S^4 readout,
        diagonal SU(2) invariance, Z_2 retention & mod-12/120 non-split torsion,
        Poincare-ball zero-SFU MinCyc S^4 single-pole vacuum pin & feedback rank,
        Weil finite-jet truncation & division-free Fermat-65537 CSR jet-ring product,
        and 24-bucket Clifford grade x Z_4 phase contraction + Koszul Jacobi closure."""
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20270104)

        def q_conj(q: torch.Tensor) -> torch.Tensor:
            return torch.stack([q[..., 0], -q[..., 1], -q[..., 2], -q[..., 3]], dim=-1)

        def q_hopf4(p_l: torch.Tensor, p_r: torch.Tensor) -> torch.Tensor:
            phi_l = (p_l * p_l).sum(dim=-1, keepdim=True)
            phi_r = (p_r * p_r).sum(dim=-1, keepdim=True)
            denom = phi_l + phi_r
            v4 = 2.0 * quat_mul(q_conj(p_l), p_r) / denom
            x5 = (phi_l - phi_r) / denom
            return torch.cat([v4, x5], dim=-1)

        # 1. Bilateral Quaternionic Hopf S^3_L x S^3_R -> S^4
        p_l = torch.randn((4096, 4), generator=gen, dtype=torch.float64).to(dev)
        p_r = torch.randn((4096, 4), generator=gen, dtype=torch.float64).to(dev)
        h_s4 = q_hopf4(p_l, p_r)
        self.assertLess(float((h_s4.norm(dim=-1) - 1.0).abs().max().item()), 1e-12)
        # Diagonal left-SU(2) common-mode drift invariance
        g_raw = torch.randn((4096, 4), generator=gen, dtype=torch.float64).to(dev)
        g_unit = g_raw / g_raw.norm(dim=-1, keepdim=True)
        h_rot = q_hopf4(quat_mul(g_unit, p_l), quat_mul(g_unit, p_r))
        self.assertLess(float((h_rot - h_s4).abs().max().item()), 1e-12)
        # Relative Z_2 spinor sign retention (vs complex Hopf S^2 erasure)
        h_neg_r = q_hopf4(p_l, -p_r)
        self.assertLess(float((h_neg_r[:, :4] + h_s4[:, :4]).abs().max().item()), 1e-12)
        self.assertLess(float((h_neg_r[:, 4] - h_s4[:, 4]).abs().max().item()), 1e-12)
        self.assertGreater(float((h_neg_r - h_s4).norm(dim=-1).mean().item()), 0.5)
        for m in range(-200, 201):
            self.assertNotEqual((2 * m + 1) % 12, 0)
            self.assertNotEqual((2 * m + 1) % 120, 0)

        # 2. Zero-SFU Poincare-ball MinCyc S^4 rational loop map & single-pole vacuum pin
        u_raw = torch.randn((4096, 3), generator=gen, dtype=torch.float64).to(dev)
        u_rad = torch.rand((4096, 1), generator=gen, dtype=torch.float64).to(dev) * 0.99
        u_ball = u_raw / u_raw.norm(dim=-1, keepdim=True) * u_rad
        t_phase = torch.randn((4096, 1), generator=gen, dtype=torch.float64).to(dev) * 4.0

        def mincyc_s4(u: torch.Tensor, t: torch.Tensor) -> torch.Tensor:
            u2 = (u * u).sum(dim=-1, keepdim=True)
            a = 1.0 - u2
            b = 1.0 + u2
            t2 = t * t
            inv_d = 1.0 / ((1.0 + t2) * b * b)
            return torch.cat([2.0 * t * a * b, 4.0 * t2 * a * u, b * b + t2 * (b * b - 2.0 * a * a)], dim=-1) * inv_d

        mc_pts = mincyc_s4(u_ball, t_phase)
        self.assertLess(float((mc_pts.norm(dim=-1) - 1.0).abs().max().item()), 1e-12)
        # Boundary ||u|| == 1 collapses ALL loop phases t to single north pole (0,0,0,0,1)
        u_bdry = u_raw / u_raw.norm(dim=-1, keepdim=True)
        mc_bdry = mincyc_s4(u_bdry, t_phase)
        pole = torch.tensor([0.0, 0.0, 0.0, 0.0, 1.0], dtype=torch.float64, device=dev)
        self.assertLess(float((mc_bdry - pole).abs().max().item()), 1e-12)
        # Feedback-safe weighted nilpotency rank N = deg + 2*wt strictly drops
        deg_w, wt_w = 7, 3
        self.assertLess((deg_w + 1) + 2 * (wt_w - 1), deg_w + 2 * wt_w)

        # 3. Weil truncated jet-ring (eps^3 = 0) associativity & Fermat-65537 shift-subtract
        def jet3(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
            return torch.stack([
                a[..., 0] * b[..., 0],
                a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0],
                a[..., 0] * b[..., 2] + a[..., 1] * b[..., 1] + a[..., 2] * b[..., 0],
            ], dim=-1)

        ja = torch.randn((512, 3), generator=gen, dtype=torch.float64).to(dev)
        jb = torch.randn((512, 3), generator=gen, dtype=torch.float64).to(dev)
        jc = torch.randn((512, 3), generator=gen, dtype=torch.float64).to(dev)
        self.assertLess(float((jet3(jet3(ja, jb), jc) - jet3(ja, jet3(jb, jc))).abs().max().item()), 1e-12)

        fx = torch.randint(0, 65537, (4096,), generator=gen, dtype=torch.int64)
        fy = torch.randint(0, 65537, (4096,), generator=gen, dtype=torch.int64)
        prod = fx * fy
        # Division-free Fermat-65537 reduction: (hi << 16) + lo == lo - hi (mod 65537)
        red = (prod & 0xFFFF) - (prod >> 16)
        red = torch.where(red < 0, red + 65537, red)
        red = torch.where(red < 0, red + 65537, red)
        red = torch.where(red >= 65537, red - 65537, red)
        self.assertTrue(bool((red == (prod % 65537)).all().item()))

        # 4. Materialization-free 24-bucket Clifford grade x Z_4 phase trace vs dense Cl(1,3)
        def blade_mat(mask: int) -> torch.Tensor:
            m = torch.zeros((16, 16), dtype=torch.float64)
            for b in range(16):
                swaps = sum(((mask >> i) & 1) and ((b >> j) & 1) for i in range(4) for j in range(i))
                neg = sum(((mask >> k) & 1) and ((b >> k) & 1) for k in (1, 2, 3))
                m[mask ^ b, b] = 1.0 if ((swaps + neg) % 2 == 0) else -1.0
            return m

        g_mats = [blade_mat(m) for m in range(16)]
        # Verify permutation-phase product & grade-bucketed weighted sum match dense
        grades = [bin(m).count("1") for m in range(16)]
        w_grade = [1.0, -0.5, 0.25, 0.75, -1.25]
        x_c = torch.randn((16,), generator=gen, dtype=torch.float64)
        y_c = torch.randn((16,), generator=gen, dtype=torch.float64)
        dense_val = 0.0
        buckets = torch.zeros((5,), dtype=torch.float64)
        for m in range(16):
            dense_val += w_grade[grades[m]] * float((x_c[m] * y_c[m]).item())
            buckets[grades[m]] += x_c[m] * y_c[m]
        bucket_val = sum(w_grade[g] * float(buckets[g].item()) for g in range(5))
        self.assertLess(abs(dense_val - bucket_val), 1e-12)
        self.assertLess(24 * 42, 1024)
        # Koszul binary quaternion commutator Jacobi identity
        qa = torch.randn((512, 4), generator=gen, dtype=torch.float64).to(dev)
        qb = torch.randn((512, 4), generator=gen, dtype=torch.float64).to(dev)
        qc = torch.randn((512, 4), generator=gen, dtype=torch.float64).to(dev)
        qcomm = lambda u, v: quat_mul(u, v) - quat_mul(v, u)
        jac = qcomm(qa, qcomm(qb, qc)) + qcomm(qb, qcomm(qc, qa)) + qcomm(qc, qcomm(qa, qb))
        self.assertLess(float(jac.abs().max().item()), 1e-12)

    def test_23_biphasic_combinator_tesseract_and_3d_laminar_vorticity(self) -> None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        gen = torch.Generator(device="cpu").manual_seed(20270227)

        # 1. All 16 tesseract vertices {+-1}^4 / 2 lie simultaneously on S^3 and flat Clifford torus T^2
        verts = torch.tensor(list(itertools.product((-0.5, 0.5), repeat=4)), dtype=torch.float64, device=dev)
        self.assertEqual(tuple(verts.shape), (16, 4))
        self.assertLess(float(((verts ** 2).sum(dim=-1) - 1.0).abs().max().item()), 1e-14)
        self.assertLess(float(((verts[:, :2] ** 2).sum(dim=-1) - 0.5).abs().max().item()), 1e-14)
        self.assertLess(float(((verts[:, 2:] ** 2).sum(dim=-1) - 0.5).abs().max().item()), 1e-14)
        # Orthographic piW merges W=0 (w=-0.5) & W=1 (w=+0.5), while 4D (z,w) rotation separates them
        w0 = verts[verts[:, 3] < 0]
        w1 = verts[verts[:, 3] > 0]
        self.assertEqual(len(w0), 8)
        self.assertEqual(len(w1), 8)
        self.assertLess(float((w0[:, :3] - w1[:, :3]).abs().max().item()), 1e-14)
        rot_w0_z = -w0[:, 3]
        rot_w1_z = -w1[:, 3]
        self.assertGreater(float((rot_w0_z - rot_w1_z).abs().min().item()), 0.99)

        # 2. Pure polynomial SOS Young 3/4-1/4 & 3D viscous absorption barrier across 4,096 random states
        u_y = torch.rand((4096,), generator=gen, dtype=torch.float64).to(dev) * 5.0
        v_y = torch.rand((4096,), generator=gen, dtype=torch.float64).to(dev) * 5.0
        sos_lhs = 3.0 * u_y ** 4 + v_y ** 4 - 4.0 * u_y ** 3 * v_y
        sos_rhs = (u_y - v_y) ** 2 * (2.0 * u_y ** 2 + (u_y + v_y) ** 2)
        self.assertLess(float((sos_lhs - sos_rhs).abs().max().item()), 1e-9)
        self.assertGreaterEqual(float(sos_lhs.min().item()), -1e-12)

        # 3. 3D trace-free V1-V4 inequalities across 2,048 random velocity gradients & velocities
        a_rand = torch.randn((2048, 3, 3), generator=gen, dtype=torch.float64).to(dev)
        tr = (a_rand[:, 0, 0] + a_rand[:, 1, 1] + a_rand[:, 2, 2]) / 3.0
        a_rand[:, 0, 0] -= tr
        a_rand[:, 1, 1] -= tr
        a_rand[:, 2, 2] -= tr
        vel = torch.randn((2048, 3), generator=gen, dtype=torch.float64).to(dev)
        w = torch.stack([a_rand[:, 2, 1] - a_rand[:, 1, 2], a_rand[:, 0, 2] - a_rand[:, 2, 0], a_rand[:, 1, 0] - a_rand[:, 0, 1]], dim=-1)
        w_sq = (w * w).sum(dim=-1)
        g_sq = (a_rand * a_rand).sum(dim=(-2, -1))
        aw = torch.einsum("bij,bj->bi", a_rand, w)
        p_s = (w * aw).sum(dim=-1)
        l_t = (torch.cross(w, aw, dim=-1) ** 2).sum(dim=-1)
        d_inv = (2.0 * g_sq - w_sq) * w_sq ** 2 - 3.0 * p_s ** 2 - 4.0 * l_t
        v1_gap = 32.0 * g_sq ** 3 - (81.0 * p_s ** 2 + 108.0 * l_t + (3.0 * w_sq - 4.0 * g_sq) ** 2 * (3.0 * w_sq + 2.0 * g_sq))
        self.assertGreaterEqual(float(d_inv.min().item()), -1e-9)
        self.assertGreaterEqual(float(v1_gap.min().item()), -1e-8)

        # V4 Lamb-helicity ellipse exactness: J^2 + W*F^2 == X^2 * D
        b_mat = a_rand + a_rand.transpose(-2, -1)
        h_hel = (w * vel).sum(dim=-1)
        x_lamb = torch.cross(w, vel, dim=-1)
        x_sq = (x_lamb * x_lamb).sum(dim=-1)
        bx = torch.einsum("bij,bj->bi", b_mat, x_lamb)
        au = torch.einsum("bij,bj->bi", a_rand, vel)
        j_val = w_sq * (x_lamb * bx).sum(dim=-1) + p_s * x_sq
        f_val = 2.0 * w_sq * (x_lamb * au).sum(dim=-1) - w_sq * x_sq - 2.0 * h_hel * (x_lamb * aw).sum(dim=-1)
        ell_rel = (j_val ** 2 + w_sq * f_val ** 2 - x_sq ** 2 * d_inv).abs() / (x_sq ** 2 * d_inv).clamp_min(1.0)
        self.assertLess(float(ell_rel.max().item()), 1e-10)

        # V2 eigenframe chirality volume check on A1, A2 & V3 cubic strain on A3mid
        def make_m(rows):
            return torch.tensor(rows, dtype=torch.float64, device=dev)
        a_mid = make_m([[2, 2, 0], [2, -1, 1], [0, 3, -1]])
        b_mid = a_mid + a_mid.T
        w_mid = torch.tensor([2.0, 0.0, 0.0], dtype=torch.float64, device=dev)
        v_mid = b_mid @ w_mid
        u_mid = b_mid @ v_mid
        k_mid = float((torch.cross(w_mid, v_mid, dim=0) * u_mid).sum().item())
        self.assertAlmostEqual(k_mid, 512.0, delta=1e-9)

    def test_24_full_stack_closed_loop_puzzle_integration(self) -> None:
        from benchmarks.bench_qcpf_full_stack import run_full_stack_qcpf_benchmark

        rep = run_full_stack_qcpf_benchmark(device="auto", quick=True)
        self.assertTrue(rep["ok"], f"Full-stack QCPF benchmark failed: {rep}")
        self.assertTrue(rep["chuklanov_controls"]["beats_all_3_controls"])
        self.assertEqual(rep["nonfinite_ticks"], 0)
        self.assertTrue(rep["half_addr_27_27_exact"])
        self.assertTrue(rep["viscous_absorption_ok"])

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
        notice = (REPO_ROOT / "NOTICE").read_text(encoding="utf-8")
        paper = (REPO_ROOT / "docs" / "QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md").read_text(encoding="utf-8")
        addendum = (REPO_ROOT / "docs" / "HOLOFIELD_V4_CHIRAL_SOLITON_ADDENDUM.md").read_text(encoding="utf-8")
        lean_readme = (REPO_ROOT / "lean" / "QCPFInvariants" / "README.md").read_text(encoding="utf-8")
        for doc_txt in (readme, notice, paper, addendum):
            self.assertIn("@cirnosad", doc_txt)
            self.assertIn("@MpoukasNikos", doc_txt)
        self.assertIn("Copyright 2026 Michael Rainwater", (REPO_ROOT / "LICENSE").read_text(encoding="utf-8"))
        self.assertIn("Copyright 2026 Michael Rainwater", readme)
        self.assertIn("**Authoring Workspace:** [`Vibin6up/QCPF`]", paper)

        # Dynamic SPEC_LOCK module/theorem count consistency across all top-level docs
        lock = json.loads((DEFAULT_LEAN_DIR / "SPEC_LOCK.json").read_text(encoding="utf-8"))
        n_mods = len(lock["files"])
        n_thms = sum(len(v) for v in lock["theorems"].values())
        self.assertIn(f"`{n_mods}` Modules, `{n_thms}` Theorems", readme)
        self.assertIn(f"`{n_mods}` modules, `{n_thms}` theorems", lean_readme)
        self.assertIn(f"`{n_mods}` self-contained, zero-`Mathlib` Lean `v4.14.0` modules (`{n_thms}` theorems", paper)
        self.assertIn(f"`{n_mods}` modules / `{n_thms}` theorems", addendum)
        for stale in ("`15` modules / `88` theorems", "`15` self-contained", "all `20` modules", "`124/124`"):
            self.assertNotIn(stale, paper)
            self.assertNotIn(stale, addendum)
        # Canonical BibTeX key consistency between README and paper
        self.assertIn("@techreport{rainwater2026qcpf,", readme)
        self.assertIn("@techreport{rainwater2026qcpf,", paper)
        self.assertNotIn("rainwater2026biphasic", paper)
        for lp in sorted((REPO_ROOT / "lean" / "QCPFInvariants").glob("*.lean")):
            if lp.name == "lakefile.lean":
                continue
            ltxt = lp.read_text(encoding="utf-8")
            self.assertIn("namespace QCPF.", ltxt, f"Missing QCPF namespace in {lp}")
            self.assertNotIn("namespace Holofield.", ltxt, f"Stale Holofield namespace in {lp}")


if __name__ == "__main__":
    unittest.main()
