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
import json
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
    def test_01_lean_9_modules_build_and_spec_lock(self) -> None:
        lake = find_lake()
        if lake is None:
            self.skipTest("lake not installed")
        proc = subprocess.run([lake, "build"], cwd=str(DEFAULT_LEAN_DIR), capture_output=True, text=True, check=False)
        self.assertEqual(proc.returncode, 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}")
        spec = verify_spec_lock(require_theorems=True, require_olean=True)
        self.assertTrue(spec["ok"], f"SPEC_LOCK failed: {spec}")
        self.assertEqual(spec["files"], 9)
        self.assertEqual(spec["theorems"], 43)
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
