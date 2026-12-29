<!--
Copyright 2026 Michael Rainwater

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-->

# `Holofield v4.0+` Clean-Room Addendum (`Sprint Q7`): Chiral DM Exchange, Zero-SFU Rational $\Phi_4^{\mathrm{log}}$, Coupled `ExactXAXB`, `NF4` L2-Hot Packing & Orthogonal Born Readout

**Author:** Michael Rainwater  
**License:** Apache License, Version 2.0 (100% clean-room; zero code, PTX, or weights copied from `LicenseRef-MITNC-1.0` sources)  
**Upstream Formal Proof:** [`ChiralDMAndVariationalPhi4.lean`](../lean/QCPFInvariants/ChiralDMAndVariationalPhi4.lean) (`13` modules / `74` theorems total in [`SPEC_LOCK.json`](../lean/QCPFInvariants/SPEC_LOCK.json))  
**Mathematical Basis:** §2.5 & §8 of [`QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md`](QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md)

---

## 1. Safe Integration Timing (Zero Collision With Active `v4.0` Build)

Apply this addendum inside `Vibin6up/Holofield` **after** the in-flight `Sprints Q0–Q6` edits finish and pass `202/202` + Gates `Q-01`–`Q-08` (or append directly as **`Sprint Q7`** right before flipping `bilateral_v4=True`).

### 1.1 Sync Checklist From Companion Repo `Vibin6up/QCPF`

1. Copy `lean/QCPFInvariants/ChiralDMAndVariationalPhi4.lean` into `Holofield`'s `lean/HolofieldInvariants/ChiralDMAndVariationalPhi4.lean`, replacing `namespace QCPF.` / `end QCPF.` with `namespace Holofield.` / `end Holofield.`.
2. Add `` `ChiralDMAndVariationalPhi4 `` to `lean/HolofieldInvariants/lakefile.lean`, run `lake build` offline (`0` errors, `0` warnings, `0` `sorry`/`admit`/`axiom`), and update `lean/HolofieldInvariants/SPEC_LOCK.json` (`13` files, `74` theorems, SHA-256 `215d0c7e...` after namespace rename).
3. Update `tests/test_holofield_lean_v4_invariants.py` to assert `files == 13`, `theorems == 74`, and mirror `test_09_chiral_dm_variational_phi4_xaxb_mp_and_nf4` from [`tests/test_qcpf_invariants.py`](../tests/test_qcpf_invariants.py).
4. Sync `docs/QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md` and `NOTICE` citations crediting `@cirnosad` (*Korobochka*) / [`evaccorp/HexODE`](https://github.com/evaccorp/HexODE) (strictly clean-room mathematical literature, zero code/PTX/weights copied) plus Landau & Lifshitz (1935), Gilbert (2004), Dzyaloshinskii (1958), Moriya (1960), Bogdanov & Yablonskii (1989), Marchenko & Pastur (1967), and Dettmers et al. (NeurIPS 2023).

---

## 2. Exact `Sprint Q7` Engineering Tasks (Clean-Room Python + `SM_86` CUDA)

All five upgrades remain behind opt-in flags until Gate **`Q-09`** clears.

### Task Q7.1 — Chiral Dzyaloshinskii–Moriya (DM) Spin-Orbit Exchange
- **Target files:** `holofield/vision3d.py`, `holofield/spinor_math.py`, `holofield/cuda/su2_cayley_kernel.cu`.
- **Change:** On odd-width `{0, ±1, ±3, ±5}` / `3×3` `S²` and `SU(2)` cortical stencils, add conservative antisymmetric cross-product exchange alongside symmetric neighbor coupling:
  $$\mathbf{B}_i^{\mathrm{DM}} = \sum_{j \in \mathcal{N}_{\mathrm{odd}}(i)} \mathbf{D}_{ij} \times \mathbf{s}_j, \qquad \mathcal{H}_{\mathrm{DM}} = \sum_{\langle i,j\rangle} \mathbf{D}_{ij} \cdot (\mathbf{S}_i \times \mathbf{S}_j).$$
- **Properties:** `0` SFUs, `6` FMAs per bond, exact antisymmetry, preserves $S^2$ tangency and monotonic LLG Lyapunov descent ($\frac{d\mathcal{H}}{dt} = -\sum_i \gamma_i \|\mathbf{S}_i \times \mathbf{B}_i\|_2^2 \le 0$), and stabilizes localized 2D topological skyrmion/soliton pockets against radial collapse.

### Task Q7.2 — Zero-SFU Variational Rational $-\nabla\Phi_4^{\mathrm{log}}$ Anti-Overshoot Stabilizer
- **Target files:** `holofield/spinor_math.py`, `holofield/holosphere.py`, `holofield/cuda/su2_cayley_kernel.cu`.
- **Change:** Replace any unguarded explicit cubic restoring term with the exact gradient of $\Phi_4^{\mathrm{log}}(\mathbf{x}) = \sum_m \frac{\ln(1 + \alpha\kappa_m g_m^2 u_m^2)}{4\alpha}$:
  $$-\nabla_{\mathbf{x}}\Phi_4^{\mathrm{log}}(\mathbf{x}) = -\sum_m \frac{\kappa_m g_m u_m\,(u_m\mathbf{g}_m + g_m\mathbf{u}_m)}{2\,(1 + \alpha\kappa_m g_m^2 u_m^2)}.$$
- **Properties:** `0` `rsqrtf` / `0` `logf` / `0` SFUs (`1` rational divide), `100%` exact symmetric Jacobian ($J = J^\top$), non-positive Euler dissipation, and eliminates discrete-time period-2 Euler spike ringing ($x - \frac{\kappa x^3}{1 + \kappa x^2} \equiv \frac{x}{1 + \kappa x^2}$).

### Task Q7.3 — Coupled Block-Triangular `ExactXAXB` Bilateral Warm-Start Pool
- **Target files:** `holofield/hemispheres.py`, `holofield/connectome.py`, `holofield/brain3d.py`.
- **Change:** Persist coupled per-agent state `(S_v1, Psi_L, Psi_R)` across consecutive embodied ticks without cross-feeding `Psi_R -> Psi_L`:
  - Run `K_cold = 16..24` on scene reset or `ExecutiveEventBoundaryDetector` jump.
  - Run `K_warm = (2, 2)` on continuous ticks via $T(X_L, X_R; u) = (F_L(X_L, u), F_R(X_R, F_L(X_L, u)))$ (`sp(J_T) = sp(J_L) U sp(J_R)`).
- **Properties:** Eliminates cross-hemisphere `RuleB` warm-start subspace shock and cuts continuous embodied compute `4–6×`.

### Task Q7.4 — Group-32 `NF4 -> L2-Hot FP16` Weight Packer & PRNG-Replacement Audit
- **Target files:** `holofield/quantization.py`, `holofield/verify.py`.
- **Change:**
  - Add clean-room group-32 Gaussian Lloyd–Max `NF4` packer (`4.5 bits/weight` on disk/RAM, unpacked **once on load** into L2-resident `FP16` buffers `< 1 MiB` inside RTX 3090's `6 MiB` L2 cache — `0` per-tick register dequantization) alongside existing `W8A8 INT8`.
  - Add `prng_replacement_audit()` inside `holofield/verify.py` evaluating **cross-matrix alignment** survival vs. norm-matched Gaussian PRNG / row permutation, preventing false pruning of `SpinorMuon`-orthogonalized weights whose single-matrix singular values sit inside the Marchenko–Pastur bulk.

### Task Q7.5 — Orthogonal Dual Uniform + Centered-Born Readout
- **Target files:** `holofield/frame_readout.py`, `holofield/vision3d.py`, `holofield/neuromodulation.py`.
- **Change:** Concatenate centered Born-density-weighted pooling $\sum_i (\Phi_i - \bar{\Phi}) X_i$ alongside uniform mean pooling $\frac{1}{N}\sum_i X_i$ for value / `EFE` readout (`< 256 B` extra weights, exact orthogonality $\langle \mathbf{1}, \Phi - \bar{\Phi}\mathbf{1}\rangle = 0$, zero constant-background leakage).

---

## 3. Preregistered Falsification Gate `Q-09`

| Metric | Target (`PASS`) | Falsification Control |
| :--- | :--- | :--- |
| Spectral stability under `5×` spike injection | `0` period-2 overshoots ($\rho_{\max} < 1.0$) | Raw explicit cubic hits $\rho_{\max} > 1.0$ |
| Coupled `ExactXAXB` `(2, 2)` warm-start KL drift | `<= 0.005` (`>= 5×` below cross-fed `RuleB`) | Cross-fed `Psi_R -> Psi_L` (`RuleB`) shocks same-board state |
| `NF4 -> L2-Hot FP16` accuracy & footprint | SQNR `>= 19.5 dB`, Top-1 drop `<= 0.3 pp`, `~2×` smaller disk vs. `W8A8` | Single-matrix MP-bulk SVD pruning drops task accuracy severely |
| Centered-Born readout orthogonality | `|cos(uniform, born_centered)| < 1e-6` | Pure uniform mean blurs bimodal/localized contrast |
| Hardware & non-regression envelope | `0 B` `SM_86` spills, active L2 `<= 4.25 MiB`, `0` `sorry`, Phase 0–6 `100%` PASS | Verify `Solis` and `Helion` untouched |

**Verification Commands (run in `Holofield` after integrating `Sprint Q7`):**
```bash
export CUDA_HOME=/usr/local/cuda
export PATH="$HOME/.elan/bin:/usr/local/cuda/bin:$PATH"
(cd lean/HolofieldInvariants && lake build)
PYTHONPATH=. python3 -m unittest tests/test_holofield_lean_v4_invariants.py -v
PYTHONPATH=. python3 -m unittest discover -s tests -v
```
