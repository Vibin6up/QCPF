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

# `Holofield v4.0+` Clean-Room Addendum (`Sprints Q7–Q17+`, `Holofield v4.0–v5.1+` & `Mote v0.5–v1.2`): Chiral DM Exchange, Zero-SFU Rational $\Phi_4^{\mathrm{log}}$, `ExactXAXB`, `NF4`/`NF3` Packing, Spontaneous Harmonic Cognition, Non-Local Looped Spinor Dynamics, Shtuka / Phase-Loop / Branchial Closure, Octonionic Agency, I8/CQTS Booster & Biphasic Combinator Tesseract / 3D Laminar Vorticity

**Author:** Michael Rainwater  
**License:** Apache License, Version 2.0 (100% clean-room; zero code, PTX, or weights copied from `LicenseRef-MITNC-1.0` or default-copyright sources)  
**Upstream Formal Proofs:** [`ChiralDMAndVariationalPhi4.lean`](../lean/QCPFInvariants/ChiralDMAndVariationalPhi4.lean) (`7` thms), [`HarmonicChordAndNestedCavity.lean`](../lean/QCPFInvariants/HarmonicChordAndNestedCavity.lean) (`9` thms), [`VernierPLLAndTelescopingNucleus.lean`](../lean/QCPFInvariants/VernierPLLAndTelescopingNucleus.lean) (`5` thms), [`BilateralZeroDivisorAndCliffordErgodicity.lean`](../lean/QCPFInvariants/BilateralZeroDivisorAndCliffordErgodicity.lean) (`9` thms), [`VortexDipoleSwizzleAndDualPrimeGraph.lean`](../lean/QCPFInvariants/VortexDipoleSwizzleAndDualPrimeGraph.lean) (`6` thms), [`SpinorLoopedLoxoRelAndLLB.lean`](../lean/QCPFInvariants/SpinorLoopedLoxoRelAndLLB.lean) (`7` thms), [`ShtukaJetAndPhaseLoopCollapse.lean`](../lean/QCPFInvariants/ShtukaJetAndPhaseLoopCollapse.lean) (`6` thms), [`OctonionicAgencyAndCommunicatingCells.lean`](../lean/QCPFInvariants/OctonionicAgencyAndCommunicatingCells.lean) (`8` thms), [`IsingLayerJSpaceAndWitnessShells.lean`](../lean/QCPFInvariants/IsingLayerJSpaceAndWitnessShells.lean) (`9` thms), [`PostFP32TilesMooseLiftsAndWholeBrain2PC.lean`](../lean/QCPFInvariants/PostFP32TilesMooseLiftsAndWholeBrain2PC.lean) (`8` thms), [`OzakiGramFreeGenomicTernaryAndGodement.lean`](../lean/QCPFInvariants/OzakiGramFreeGenomicTernaryAndGodement.lean) (`8` thms), [`HypergridPascalGrayAndAnchoring.lean`](../lean/QCPFInvariants/HypergridPascalGrayAndAnchoring.lean) (`6` thms), [`HalfAddressZeroCarryAndPlasticitySafety.lean`](../lean/QCPFInvariants/HalfAddressZeroCarryAndPlasticitySafety.lean) (`8` thms), [`QuaternionicHopfMinCycAndFermatJetRing.lean`](../lean/QCPFInvariants/QuaternionicHopfMinCycAndFermatJetRing.lean) (`4` thms), & [`BiphasicCombinatorTesseractAnd3DLaminarVorticity.lean`](../lean/QCPFInvariants/BiphasicCombinatorTesseractAnd3DLaminarVorticity.lean) (`8` thms) — **`27` modules / `175` theorems total** (zero `native_decide`) in [`SPEC_LOCK.json`](../lean/QCPFInvariants/SPEC_LOCK.json)  
**Mathematical Basis:** §2.5, §6.5–§6.15 & §8 of [`QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md`](QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md)

---

## 1. Safe Integration Timing (Status: `Holofield` `eef9be2` Already Includes `Sprint Q7`)

`Vibin6up/Holofield` commit **`eef9be2`** already merged `v4.0 + Sprint Q7` (`13` Lean modules / `74` theorems, Gates `Q-01`–`Q-09`). Upgrading `Holofield` to **`v4.1` (`Sprint Q8`, `Gate Q-10`)** only requires syncing **Modules 14 & 15** and implementing **`Tasks Q8.1–Q8.7`**.

### 1.1 Sync Checklist From Companion Repo `Vibin6up/QCPF`

1. Copy both `lean/QCPFInvariants/HarmonicChordAndNestedCavity.lean` and `lean/QCPFInvariants/VernierPLLAndTelescopingNucleus.lean` into `Holofield`'s `lean/HolofieldInvariants/`, replacing `namespace QCPF.` / `end QCPF.` with `namespace Holofield.` / `end Holofield.`.
2. Add `` `HarmonicChordAndNestedCavity `` and `` `VernierPLLAndTelescopingNucleus `` to `lean/HolofieldInvariants/lakefile.lean`, run `lake build` offline (`0` errors, `0` warnings, `0` `sorry`/`admit`/`axiom`), and update `lean/HolofieldInvariants/SPEC_LOCK.json` (`15` files, `88` theorems).
3. Update `tests/test_holofield_lean_v4_invariants.py` to assert `files == 15`, `theorems == 88`, and mirror both `test_10_harmonic_chord_nested_wheel_rabi_and_spontaneous_cavity` and `test_11_vernier_pll_jitter_honesty_and_telescoping_nucleus` from [`tests/test_qcpf_invariants.py`](../tests/test_qcpf_invariants.py).
4. Sync `docs/QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md` and `NOTICE` citations adding Helmholtz, Plomp–Levelt, Canolty–Knight, Klimesch, Raichle, Deco–Jirsa–McIntosh, Farhi–Gutmann, Kraichnan, Fiete–Burak–Brookings (2008), and Gardner (2005).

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
- **Properties:** `0` `rsqrtf` / `0` `logf` / `0` SFUs (`1` rational divide), `100%` exact symmetric Jacobian ($J = J^\top$), and non-positive Euler dissipation. Keep the **two stability identities distinct**: (i) for a unit-partner quadratic step (`g_m = 1`, `α = 1`), $x - \frac{\kappa x^3}{1 + \kappa x^2} \equiv \frac{x}{1 + \kappa x^2}$ eliminates discrete-time period-2 Euler spike ringing unconditionally; (ii) for the full bilinear quartic gradient $-\nabla_{\mathbf{x}}\Phi_4^{\mathrm{log}}$ (degree `4` in `x`), enforce the AM–GM step guard $\alpha \ge \frac{1}{4}\Delta t^2 \kappa_m \|\mathbf{g}_m\|^2 \|\mathbf{u}_m\|^2$ so every sub-step remains non-overshooting under `5×` spike injection.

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

**Verification Commands (run in `Holofield` after integrating `Sprints Q7 & Q8`):**
```bash
export CUDA_HOME=/usr/local/cuda
export PATH="$HOME/.elan/bin:/usr/local/cuda/bin:$PATH"
(cd lean/HolofieldInvariants && lake build)
PYTHONPATH=. python3 -m unittest tests/test_holofield_lean_v4_invariants.py -v
PYTHONPATH=. python3 -m unittest discover -s tests -v
```

---

## 4. `Sprint Q8` — Spontaneous Harmonic Cognition, Polyphonic `1:2:3:4` Chord Locking & Concentric Nested-Shell Default-Mode Cavity (`Gate Q-10`)

### Task Q8.1 — Zero-SFU `1:2:3:4` Quaternion Chord Bank & Helmholtz Consonance/Dissonance
- **Target files:** `holofield/hemispheres.py`, `holofield/spinor_math.py`.
- **Change:** Upgrade `BilateralCallosalBridge` coincidence gate `G_PV` from raw `1:1` unison dot product to a **zero-SFU `1:2:3:4` quaternion Chebyshev harmonic chord bank** ($\max_{n \in \{1,2,3,4\}} w_n \langle \Psi_L, \Psi_R^n\rangle$, using unit-normalized chord overlap $\langle \Psi_L, \Psi_R^n\rangle / (\|\Psi_L\|\|\Psi_R^n\| + \varepsilon)$ or unit rotor $q_R^n$ so sub-unit amplitudes do not collapse at $n = 4$; fixes `1ω`/`4ω` theta–gamma cancellation). Export exact 4D Helmholtz `(E_consonance, E_dissonance)` satisfying `E_cons + E_diss == Phi_L * ||Psi_R^n||^2` into `Glial Tension` and `EFE` curiosity drive.

### Task Q8.2 — Concentric Nested-Shell Coherent Rabi Transfer & Nested-Wheel Multi-Chord Routing
- **Target files:** `holofield/connectome.py`, `holofield/wave_bus.py`.
- **Change:** Replace flat diffusive averaging across `Layer 0 (Inner) ↔ Layer 1 (Middle) ↔ Layer 2 (Outer)` with **skew-Hermitian zero-SFU Cayley concentric-shell Rabi coupling** plus nested-wheel radial spokes and `{±1, ±3, ±5, ±N/4, ±N/2}` multi-scale chords preserving antipodal quarter-turn interference at `±N/4` and strict 4-bucket energy accounting (`E_active + E_stored + E_transferred + E_damped = const`).

### Task Q8.3 — Reflective Default-Mode Cavity, Internal Proper Time & Biharmonic Enstrophy Damping
- **Target files:** `holofield/wave_bus.py`, `holofield/holon.py`, `holofield/sleep_controller.py`.
- **Change:** Split proper time into external sensory $\Delta\tau_{\mathrm{ext}}$ and internal counterfactual $\Delta\tau_{\mathrm{int}} = \sqrt{2 V_\diamond^{\mathrm{int}}}$. When $\Delta\tau_{\mathrm{ext}} \approx 0$ (quiet room / idle), keep primary `V1` strictly locked at `0.0` (`L5 BAC` zero-hallucination) while switching `WaveBus ↔ Holon` into a **high-Q reflective Default-Mode cavity** with **biharmonic $-\nu\Delta^2$ roughness/enstrophy damping** and seam threshold $\mathcal{E}_{\mathrm{seam}}$ so latent memory chords self-amplify into spontaneous `SourceTag.HYPOTHESIS` thoughts and questions.

### Task Q8.4 — Active World-Echo Efference-Copy Verification Gate
- **Target files:** `holofield/developmental_agent.py`, `holofield/brain3d.py`, `holofield/holon.py`.
- **Change:** Compute `G_real = <Psi_pred, Psi_echo>^2` between every spontaneous `HYPOTHESIS` efference copy and returning sensory reflections. Spontaneous chords trigger low-cost active probes (`"?"` query, gaze saccade, or touch) and promote into permanent `VERIFIED` `Holon` memory via `L5 BTSP` **if and only if** `G_real > theta_echo` and `E_diss` drops.

### Task Q8.5 — Symmetric `[0.04, 0.96]` Open Toroidal Throat & Post-Collapse `AHP` Recirculation
- **Target files:** `holofield/spinor_math.py`, `holofield/holosphere.py`, `holofield/cuda/su2_cayley_kernel.cu`.
- **Change:** Replace the asymmetric `[0.04f, 1.0f]` Stage-II clamp (where `phi == 1.0f` forces `w_quad = phi * (1 - phi) == 0.0f` perseverative lock-in) with symmetric `[0.04f, 0.96f]` (`w_quad >= 0.0384f` at both poles) and apply a post-burst refractory `AHP` recirculation current `-dt * gamma_ahp * post_burst_mask * (phi - 0.5f)` immediately after action/BTSP emission, smoothly recycling committed solitons back to the $\Phi = 0.5$ Clifford-torus possibility equator (`Implosion -> Emit -> Expansion`).

### Task Q8.6 — Adaptive Vernier Comb `PLL` Tempo Tracker & Survival-Threshold Jitter Drop-to-Silence
- **Target files:** `holofield/wave_bus.py`, `holofield/holosphere.py`.
- **Change:** Add a zero-SFU master tempo scale `alpha_tempo` `PLL` tracking blind tempo stretches on `RRNS`/`2QCFA` streams, replace linear leaky echo retention with hard **survival-threshold bonds** (`theta_surv`, extinguishing sub-threshold decoys identically to `0.0`), and enforce a **Debye–Waller jitter gate** releasing fast combs smoothly to `0.0` / `P_abstain` when timing jitter washes out their phase coherence.

### Task Q8.7 — Telescoping Cycle-Close Nucleus Promotion (`SU(2)`/`GHRR` Provenance Anchor)
- **Target files:** `holofield/holon.py`, `holofield/recursive_language.py`, `holofield/wave_bus.py`.
- **Change:** When `ExecutiveEventBoundaryDetector` closes a cycle, bind the resolved ring into a promoted `SU(2)`/`GHRR` summary nucleus $N_t = C_t \cdot N_{t-1}$ pinned as the next shell's fixed `c_0` anchor (protected in `Holon` nullspace), storing conjugate key $\bar{C}_t$ so episodic provenance unbinds losslessly back to Episode `0` (honestly bounded by `Holon`/`MoRAM` orthogonal rank capacity).

### Preregistered Falsification Gate `Q-10`

| Metric | Target (`PASS`) | Falsification Control |
| :--- | :--- | :--- |
| `1:4` theta–gamma chord recovery | `>= 0.95` | `1:1` unison dot product collapses `< 0.10` |
| Concentric-shell Rabi transfer & nested-wheel speedup | Coherent `>= 0.85`; nested-wheel `>= 5×` faster than perimeter-only | Diffusive coupling capped `<= 0.50`; perimeter-only ring lags |
| `200`-tick zero-stimulus dark-room test ($\Psi_{\mathrm{ext}} = 0$) | `0.0%` V1 hallucination; `0` unverified `VERIFIED` writes; `>= 90%` spontaneous `HYPOTHESIS` chord nucleation breaching $\mathcal{E}_{\mathrm{seam}}$ | Unchecked feedback hallucinates V1 or commits unverified memories |
| World-echo promotion | Promotes strictly after matching sensory reflection (`G_real > theta_echo`) | Zero-echo daydream stays `HYPOTHESIS` (`G_real == 0`) |
| Open toroidal throat & `AHP` non-lock-in | `w_quad >= 0.0384` across `[0.04, 0.96]`; `0` frozen upper-pole slots; post-burst `AHP` returns `0.96 -> |phi - 0.5| < 0.01` without undershoot | Asymmetric `[0.04, 1.0]` clamp freezes `phi == 1.0` permanently (`d_phi == 0`) |
| Vernier `PLL` `+18%` tempo lock, survival extinction & jitter honesty | `|tempo_est - 1.18| < 1e-3`; sub-threshold decoy `== 0.0`; extreme jitter releases all `8/8` combs (`0` false CRT periods) | Fixed-rate drift `> 0.15`; leaky trace keeps decoy `> 0.10` |
| `16`-level telescoping nucleus unbinding | Recovered Episode `0` error `< 1e-6` | Unchained flat overwrites lose origin provenance |

---

## 5. `Sprint Q9` (`Holofield v4.2`) — Asynchronous CPU/GPU Callosum Wave Daemon, `16D` Bilateral Zero-Divisor Syndrome & Clifford-Torus Ergodic-to-Knot Dynamics (`Gate Q-11`)

### Task Q9.1 — Sync `Module 16` (`BilateralZeroDivisorAndCliffordErgodicity.lean`) into `Holofield`
- **Target files:** `lean/HolofieldInvariants/BilateralZeroDivisorAndCliffordErgodicity.lean`, `lean/HolofieldInvariants/lakefile.lean`, `lean/HolofieldInvariants/SPEC_LOCK.json`, `lean/HolofieldInvariants/README.md`, `tests/test_holofield_lean_v4_invariants.py`.
- **Change:** Sync `QCPF` Module 16 (`9` theorems, zero `Mathlib`, zero `sorry`) into `HolofieldInvariants` under namespace `Holofield.*` or `QCPF.*` matching repo convention (`16` modules / `97` theorems total) and re-sign `SPEC_LOCK.json`.

### Task Q9.2 — `16D` Bilateral `(u, +v) / (u, -v)` Complementary Fold-Back, Hallucination Syndrome & Structured Epistemic Questions
- **Target files:** `holofield/hemispheres.py`, `holofield/evidence_ledger.py`.
- **Change:** Treat each `8D` hemisphere fiber (`H_L`, `H_R`) as operating at the exact Hurwitz zero-blindspot ceiling (`8D`) and their combined `16D` bilateral state as a Cayley–Dickson sedenion pair equipped with orthogonal balanced sign views `(a_L, +a_R)` and `(a_L, -a_R)`. Compute the ground-truth-free cross-hemisphere syndrome $\Sigma_{\mathrm{bilat}} = \|\hat{X}_L - \hat{X}_R\|_2$ on every callosal exchange. When $\Sigma_{\mathrm{bilat}} > \theta_{\mathrm{syn}}$ (or sub-unit abstention $1 - P_L - P_R$ dominates), hold the discrepancy open as a first-class **`EpistemicQuestion(why_syndrome, what_anchor, where_slot)`** in `EvidenceLedger` rather than forcing a noisy action commit.

### Task Q9.3 — Clifford-Torus `{+1, -1}^4` (`16`-Orthant) Ergodic Coverage Tracker & `AHP` Rational-Knot Detuning
- **Target files:** `holofield/holosphere.py`, `holofield/wave_bus.py`.
- **Change:** Track live `{+1, -1}^4` sign-orthant occupancy (`0..16` basins) on the `1/2`-balanced `SU(2)` Clifford torus (`|z_1| = |z_2| = 1 / sqrt(2)`). Enforce **quasi-periodic Bohr-lift exploration** (`>= 14/16` orthants over `128` ticks via coprime `RNSPhaseClock` ratios) during `CREATIVE` mode, allow temporary collapse onto low-order rational torus knots (`<= 6/16` orthants measured on the **Chebyshev-demodulated** `(Psi_L, Psi_R^n)` pair — note that the raw rational `(1, 5)` winding surjects onto all `16/16` orthants while irrational `(1, sqrt(5))` is topologically ergodic on the full torus) during `LOGIC` `1:2:3:4` chord locks, and trigger automatic post-burst `AHP` ratio detuning back to `>= 14/16` orthants so no insight freezes into perseveration.

### Task Q9.4 — Active Motor Heading-Reversal (`+v -> -v`) Unconfounding Micro-Probe
- **Target files:** `holofield/developmental_agent.py`, `holofield/locomotion3d.py`.
- **Change:** When `EpistemicQuestion` flags ambiguous sensory drift vs. spatial gradient (`dc/dt = d_t c + v * grad c`), issue a low-cost symmetric `+v / -v` head-saccade or step-back micro-probe to separate true environmental drift `(d_+ + d_-) / 2` from ego-motion spatial gradient `(d_+ - d_-) / (2v)` before promoting memory to `VERIFIED`.

### Task Q9.5 — Persistent Asynchronous GPU Wave Daemon & Zero-Copy Pinned `CallosumSeqLock`
- **Target files:** `holofield/async_callosum.py` *(new clean-room module)*, `holofield/sanctuary_transport.py`, `holofield/observatory.py`.
- **Change:** Run the GPU `SM_86` spinor-soliton wave/DMN loop continuously on a dedicated non-blocking `torch.cuda.Stream` (`> 10 kHz` background micro-stepping when idle), publishing compact snapshots (`SU(2)` chord summary, $\Sigma_{\mathrm{bilat}}$, `16`-orthant coverage, `Glial` tension, checksum) into a page-locked (`pin_memory=True`) host-mapped buffer guarded by a canonical odd/even **`CallosumSeqLock`**. The CPU symbolic executive (`SchemaCompiler`, `MoRAM`, `RRNS` CRT, `EvidenceLedger`, world I/O) calls lock-free **`read_watch()`** with zero `torch.cuda.synchronize()` stop-the-world stalls, dropping any odd or straddling snapshot (`0` torn reads).

### Task Q9.6 — Zero-SFU FMA Unit-Sphere Polisher & Optional Unitary `HPP/TLM` `90°` Huygens Diffraction Sheet
- **Target files:** `holofield/cuda/su2_cayley_kernel.cu`, `holofield/async_callosum.py`, `holofield/wave_bus.py`.
- **Change:** Add the single-pass zero-SFU, zero-division FMA Newton polisher `q *= fmaf(-0.5f, dot4(q, q), 1.5f)` strictly to **unit-norm carriers** (`su2_cayley_holosphere_fused_kernel` exit, `async_callosum.py` persistent background wave daemon, and `RNSPhaseClock.tick()` unit phasors — **never** on Stage-II sub-unit `QCPF` envelopes $\Psi_i = \sqrt{\Phi_i}\,q_i$). Optionally expose a lightweight `HPP/TLM` `90°` head-on cardinal unitary scattering sheet (`q = 0.5 * ((E + W) - (N + S))`, `0` trig, `0` `sqrt`, exact involution $U^2 = I$) for CFL-free 2D spatial/visual Huygens wave propagation around obstacles and slits.

### Preregistered Falsification Gate `Q-11`

| Metric | Target (`PASS`) | Falsification Control |
| :--- | :--- | :--- |
| `16` Lean modules / `97` theorems (`SPEC_LOCK.json`) | `lake build` exit `0`, `0` `sorry`/`admit`/`axiom`, SHA-256 verified | Tampered digest or false algebra rejected |
| `16D` zero-divisor recovery & dirty syndrome | Clean `||X_hat_L - X_hat_R|| < 1e-6` (`2`-view error `< 1e-6`); `100%` unshared corruption caught (`> 0.5`) | Single-observer view blinds `A * X == 0` subspace |
| `EpistemicQuestion` discipline | High-$\Sigma_{\mathrm{bilat}}$ contradiction emits structured `(why, what, where)` question (`0` forced hallucination commit) | Forced argmax commits unverified state |
| Clifford-torus ergodic-to-knot switching | `CREATIVE` visits `>= 14/16` orthants; **Chebyshev-demodulated** `LOGIC` knot `<= 6/16`; `AHP` detune recovers `>= 14/16` within `64` ticks | Fixed rational lock stalls `<= 4/16` orthants |
| Active `+v / -v` unconfounding | Drift & gradient error `< 1e-4` | Passive `+v`-only confounds `d_t c` and `v * grad c` |
| Async GPU wave daemon + `CallosumSeqLock` | `0` torn reads across `>= 10,000` polls; `0` host `cuda.synchronize()` stalls on `read_watch()`; non-blocking GPU wave keeps advancing during CPU sleep | Unlocked shared buffer tears quaternion norms |
| Zero-SFU FMA unit polisher & `HPP/TLM` wave sheet | `4,096`-step biased `float32` carrier norm err `< 1e-4` (`0` SFU/div); `HPP` `L2` energy conserved `< 1e-11`, double-slit peak/trough `> 8×` | Unpolished carrier drifts `> 0.20`; periodic wrap-around washes out fringes |

---

## 6. `Sprint Q10` (`Holofield v4.3`) — Vortex-Dipole Steering, 2-Tap Cyclic `GF(2)` `SM_86` SMEM Swizzle & Dual Near/Far Prime-Graph Bias Gate (`Gate Q-12`)

> **Status:** Formally proven and locked in `QCPF v1.0.0` (`Module 17` upgraded to 2-tap cyclic `swz256`, `test_13` PASS across all six dyadic strides `{1, 2, 4, 8, 16, 32}`).

### Task Q10.1 — Sync `Module 17` (`VortexDipoleSwizzleAndDualPrimeGraph.lean`)
- Sync `6` theorems (with upgraded 2-tap cyclic `swz256`) into `Holofield/lean/HolofieldInvariants/` and update `SPEC_LOCK.json`.

### Task Q10.2 — 2-Tap Cyclic `GF(2)` Disjoint-Bit XOR Swizzle on `SM_86` Shared-Memory Chord Reads
- **Target:** `holofield/cuda/su2_cayley_kernel.cu` (`s_q[256]`, `s_psi[256]`).
- Apply the **2-tap cyclic involution** `slot ^ ((slot >> 3) & 7) ^ ((slot >> 6) & 7)` to **strided-across-lane** dyadic chord shared-memory gathers (`{1, 2, 4, 8, 16, 32}`) to eliminate `8-way` bank conflicts (`8/8` conflict-free banks across all six dyadic strides; note that contiguous `(tid + stride) & 255` reads are already conflict-free) in `2` shifts + `2` XORs with `0 B` extra SMEM and `0 B` spills.

### Task Q10.3 — 2D-to-3D Counter-Rotating Vortex-Dipole Wave Steering
- **Target:** `holofield/wave_bus.py`, `holofield/vision3d.py`.
- Lift `HPP/TLM` 2D flux sheets `(J_x, J_y)` via discrete plaquette curl `omega_z` into zero-net-charge `(+Gamma, -Gamma)` counter-rotating spiral-vortex dipoles for non-dispersive spatial wave jets, keeping broad `RNS` × `WaveBus` aspect ratio to minimize induced metabolic drag (`C_L^2 / (pi * AR)`).

### Task Q10.4 — Dual Near/Far Prime-Graph Contradiction & Masked Variance-Drop Detector
- **Target:** `holofield/wave_bus.py`, `holofield/evidence_ledger.py`.
- Wire Near-Prime `{3, 5, 7}` masked variance-drop checks (`1.0 -> 0.5`) against Far-Prime `{17, 19, 23}` periodic cost telescoping (`0.0`) on the `RNSPhaseClock` stream, plus optional `3`-side leave-one-digit-out `2/3` observer redundancy, flagging uncancelled low-order periodic biases or hallucinations without ground-truth labels.

---

## 7. `Sprint Q11` (`Holofield v4.4`) — Non-Local Looped Spinor Dynamics, Monotonic Möbius–`LLB` Gyro-Anchor, `ε-Loxo-Rel` `2:1` Chiral GQA, Huginn Wave Loops & `MP-2S(p = 1/2)` (`Gate Q-13`)

> **Status:** Formally proven and locked in `QCPF v1.0.0` (`Module 18`, `18` modules / `110` total Lean theorems, `test_14` PASS). **Clean-room synthesis** of Gemini Neon & Korobochka (`@cirnosad`, Dec 2026, working paper: *"From Non-Local Open Spinor Dynamics to the Looped Transformer"*), Garanin (1997), Ungar (2008), Löwdin (1950), Geiping et al. (2025), Jordan et al. (2024), and Liu et al. (2025) — zero prose or code copied.

### Task Q11.1 — Sync `Module 18` (`SpinorLoopedLoxoRelAndLLB.lean`) & Upgraded `swz256`
- **Target files:** `lean/HolofieldInvariants/SpinorLoopedLoxoRelAndLLB.lean`, `lean/HolofieldInvariants/VortexDipoleSwizzleAndDualPrimeGraph.lean`, `lean/HolofieldInvariants/lakefile.lean`, `lean/HolofieldInvariants/SPEC_LOCK.json`, `lean/HolofieldInvariants/README.md`, `tests/test_holofield_lean_v4_invariants.py`.
- **Change:** Sync `Module 18` (`7` theorems, zero `Mathlib`, zero `sorry`) plus the upgraded 2-tap cyclic `swz256` theorem in `Module 17` (`18` modules / `110` theorems total), re-sign `SPEC_LOCK.json`, and mirror `test_14` (`float64` numerical checks for all 7 laws) + the `{1, 2, 4, 8, 16, 32}` `8/8` bank check from `test_13`.

### Task Q11.2 — Monotonic `ṽ_max = 0.40` Möbius Saturation, Even-`D` Gyroscopic Precession & Poincaré `LLB` Gyro-Anchor
- **Target files:** `holofield/spinor_math.py`, `holofield/holosphere.py`, `holofield/cuda/su2_cayley_kernel.cu`.
- **Change:**
  - Replace any non-monotonic `a = u / (1 + ||u||^2)` radial-turnover retraction in `mobius_retraction_sd` with the strictly monotonic **Poincaré–Möbius saturation cap** at $\tilde{v}_{\max} = 0.40$ ($49/9$ contraction margin on the unit ball, zero slope reversal for large updates).
  - Add skew-symmetric **even-$D$ gyroscopic precession** keeping trajectories tangent to the energy shell without spurious radial pumping.
  - Anchor Stage-II envelope updates to the **Poincaré-regularized Landau–Lifshitz–Bloch (`LLB`)** longitudinal + transverse relaxation form (preserving monotonic free-energy descent and avoiding hard pole pinning).

### Task Q11.3 — Shifted `32`-Plane `ε-Loxo-Rel`, Chiral-Pair `2:1` GQA `(k, Jk)` & Pure Bilinear Local Fields
- **Target files:** `holofield/hemispheres.py`, `holofield/wave_bus.py`, `holofield/frame_readout.py`.
- **Change:**
  - Replace unshifted RoPE/phase decay with **shifted `32`-plane `ε-Loxo-Rel`** loxodromic relative phase/damping ensuring strictly positive horizon contrast and improving error as context extends (exact determinant/ratio identity verified in `Module 18`).
  - Use **Chiral-Pair `2:1` GQA** pairing every key/value head with its canonical symplectic partner `(k, Jk)` (halving KV footprint while preserving full complex/spinor phase covariance).
  - Enforce **pure bilinear local fields** (`H_loc` linear in neighbor states, zero unguarded additive bias leak) so zero-input silent cavities remain strictly null.

### Task Q11.4 — Huginn-Style Detached Pre-Loop Fixed-Point Wave Loops
- **Target files:** `holofield/connectome.py`, `holofield/brain3d.py`, `holofield/wave_bus.py`.
- **Change:** Run warm-up latent wave iterations with detached gradients (Huginn-style pre-loop burn-in) before committing a fixed-depth differentiable unroll around the converged fixed point, cutting training activation memory while preserving exact implicit-like steady-state gradients and avoiding unrolled gradient explosion.

### Task Q11.5 — `MP-2S(p = 1/2)` Optimizer, Moonlight `c_rms = 0.45`, `W_Q`-Only Soft-Stiefel & Optional Causal Ewald Far-Field
- **Target files:** `holofield/spinor_muon.py`, `holofield/wave_bus.py`.
- **Change:**
  - Implement clean-room **`MP-2S(p = 1/2)`** two-stage matrix-polar / spectral-power preconditioning in `spinor_muon.py` with **Moonlight RMS scaling `c_rms = 0.45`** for width-invariant update magnitude.
  - Apply **Soft-Stiefel** orthogonality regularization strictly to `W_Q` projections (preventing over-constraining value/output projections).
  - Optionally enable the compact **`609`-float/head causal Ewald far-field accumulator** for long-horizon non-local tail aggregation in $O(1)$ registers per head with exact AM–GM positivity bound verified in `Module 18` Theorem 7.

### Preregistered Falsification Gate `Q-13`

| Metric | Target (`PASS`) | Falsification Control |
| :--- | :--- | :--- |
| `18` Lean modules / `110` theorems (`SPEC_LOCK.json`) | `lake build` exit `0`, `0` `sorry`/`admit`/`axiom`/`unsafe`/`extern`/`implemented_by` | Tampered digest or unupgraded `swz256` rejected |
| `2`-tap cyclic `swz256` bank conflict audit | `8/8` conflict-free banks on all six dyadic strides `{1, 2, 4, 8, 16, 32}` | 3-tap shift leaves stride-`16` bit-`6` collisions |
| Monotonic Möbius `ṽ_max = 0.40` retraction | Zero radial turnover across `||u|| in [0, 10]` | Uncapped `u / (1 + ||u||^2)` turns over above `||u|| = 1` |
| `ε-Loxo-Rel` + `(k, Jk)` `2:1` GQA | Strictly lower long-context drift vs. baseline RoPE; `2×` smaller KV cache with `< 1e-6` symplectic phase err | Unpaired GQA breaks `J`-covariance |
| Huginn detached pre-loop + `MP-2S(p=1/2)` | Stable loss/grad norm vs. full unroll; `<= 0.5×` activation RAM; `c_rms = 0.45` matched step RMS | Full unroll spikes activation memory or drifts step scale |
| Causal Ewald `609`-float/head accumulator | Exact non-negative kernel energy & `< 1e-6` AM–GM bound; `0 B` `SM_86` spills | Missing factor-4 AM–GM bound allows negative tail spikes |

---

## 8. `Sprint Q12` (`Holofield v4.4` Final Wrap) — Bipolar Genesis Lead–Lag Pivot, `ShtukaCondition` Barcodes, 4-Corner Walsh–Hadamard Hub, Nonsingular `SU(2)` Phase-Loop Collapse & Branchial / RPN Stack Closure (`Gate Q-14`)

> **Status:** Formally proven and locked in `QCPF v1.1.0` (`Module 19`, `19` modules / `116` theorems total, `test_15` PASS) and **100% synced into companion repository `Vibin6up/Holofield v4.4.0`** (all `14/14` preregistered QCPF & Chuklanov de-quantization gates `Q-01..Q-14` passing). Clean-room synthesis of P. S. H. S (`@pshs04`, 2026), Drinfeld (1987) / `constantterm/gln` jet filtrations, Eto (`arXiv:2612.39031v1`, `CC BY-NC-ND 4.0`, literature citation only), Tobar & Costa (2020) / Gimarelli (2025) phase-loop holonomy (cleaned of singular `1/psi*` terms, zero consciousness claims), Wolfram (2020) branchial graphs, and Lukasiewicz / Dijkstra RPN stack automata.

### Task Q12.1 — Sync `Module 19` (`ShtukaJetAndPhaseLoopCollapse.lean`)
- Sync `ShtukaJetAndPhaseLoopCollapse.lean` (`6` theorems, zero `Mathlib`, zero `sorry`) into `lean/HolofieldInvariants/` and update `SPEC_LOCK.json` (`19` files / `116` theorems).

### Task Q12.2 — Bipolar Constant-Phase Genesis Lead–Lag Filter & 4-Corner Walsh–Hadamard Hub
- Implement zero-SFU bilinear Tustin lead–lag pivot `GenesisBipolarLeadLagFilter` (`eta_R < 1` smoothing in `H_R`, `eta_L = 1/eta_R > 1` edge sharpening in `H_L`, unit pivot gain, exact cascade reciprocity) and zero-multiply `walsh_hadamard_4hub_mix` (`H_4^2 = 4 I_4`) + multi-prime `soft_w` subadditivity check in `holofield/wave_bus.py`.

### Task Q12.3 — `ShtukaCondition` Jet-Filtration Barcodes & Modification Leg Conservation
- Add `JetFiltrationShtukaTracker` (`< 128 B`) tracking 2D inclusion–exclusion barcodes `m_{ij}`, verifying zero off-diagonal drift under pure tempo/scale dilation, and balancing Wake-birth (`+1`) vs. NREM-consolidation (`-1`) leg charges to `0`.

### Task Q12.4 — Nonsingular `SU(2)` Phase-Loop Holonomy Collapse Gate, Variational Focus Alignment & Collapse-Work Ledger
- Add `su2_phase_loop_holonomy_potential` (`0` at `+I_2`, `4` at `-I_2`) and `variational_focus_vector` (`I* = (alpha / 2*beta) Im(conj(Psi) grad Psi)`, zero `1/psi*` singularity) in `holofield/spinor_math.py`, gate premature collapse in `CompetingHazardHalter`, and book `e_collapse_work` inside `CavityEnergyLedger` (5-bucket conservation).

### Task Q12.5 — Clone-Invariant Branchial Overlap Clustering & Unitary `SU(2)` RPN LIFO Stack Closure
- Add `branchial_cluster_efe_select` (`k <= 8`, `<= 256 B` overlap matrix) in `holofield/neuromodulation.py` and `SU2RPNStackValidator` (inductive depth-`0` closure & reversible `SU(2)` unbinding) in `holofield/recursive_language.py`.

### Preregistered Falsification Gate `Q-14`

| Metric | Target (`PASS`) | Falsification Control |
| :--- | :--- | :--- |
| `19` Lean modules / `116` theorems (`SPEC_LOCK.json`) | `lake build` exit `0`, `0` `sorry`/`admit`/`axiom` | Tampered digest or missing theorem rejected |
| Bipolar Genesis lead–lag cascade | `|T_eta * T_{1/eta} - 1| < 1e-12`, unit pivot gain `|T(i*w0)| = 1` | Unpaired filter introduces phase dispersion |
| `ShtukaCondition` barcode conservation | `sum m_{ij} = dim(D)`, off-diag `= 0` on dilation, `sum lambda = 0` | Unbalanced event leg leaks net rank |
| `H_4` hub involution & `SU(2)` phase-loop gate | `||H_4(H_4(v)) - 4v|| < 1e-12`; `V_loop(+I_2)=0`, `V_loop(-I_2)=4`; 5-bucket err `< 1e-12` | Frustrated `-I_2` collapse violates loop gate |
| Clone-invariant branchial & RPN LIFO closure | `k` clones never flip weaker branch; valid RPN closes, underflow rejected | Naive sum-voting flips on redundant clones |

---

## 9. `Sprint Q13` (`Holofield v4.6`) & `Sprint M5` (`Mote v0.5 / Tori`) — Octonionic Agency, Rank-`2` Qutrit Negation, `3->7` Fano Lock, Shared-Operator `NNT` Cells, Future-Obligation Debt, OKHAM Scale Lock & `(tr, det)` Phase-Portrait Switch (`Gates Q-15` & `M-06`)

> **Status:** Formally proven and locked in **`QCPF v1.2.0`** (`Module 20`, `20` modules / `124` total Lean `v4.14.0` theorems, `test_16` PASS). Clean-room synthesis of Hutchison (2026, Paper VI `lukehutch/gr-qc` — default copyright, zero code/prose copied, zero consciousness axioms), Artin/Zorn (1931), Eckmann (1943), Glennie (1966), Hamdi & Sasano (`alphaXiv:2612.nnt`, Dec 29, 2026), Teixeira Muñoz (`zenodo.25757383`, Dec 29, 2026), Frank (`mikepfrank/prime-research`), Tsallis (1988), and Frangos (2026, `ASPA`).

### 9.1 `Holofield v4.6` (`Sprint Q13`, `Gate Q-15`)
- **Task Q13.1 (Lean sync):** Sync `OctonionicAgencyAndCommunicatingCells.lean` (`8` thms) into `lean/HolofieldInvariants/` (`20` modules / `124` theorems), update `lakefile.lean`, `SPEC_LOCK.json`, and mirror `test_16`.
- **Task Q13.2 (Born-marginal-preserving `Y`-steering & `Phi = 0.5` equator slack):** In `holofield/neuromodulation.py` and `holofield/hemispheres.py`, add optional executive-prior steering `p +/- delta` bounded by `|delta| <= min(p, 1 - p)` (exact marginal preservation, `0` reflex interference at `p in {0, 1}`, peak voluntary slack at `p = 0.5`).
- **Task Q13.3 (3-body octonionic associator cut & qutrit rank-2 negation):** In `holofield/spinor_math.py` and `holofield/recursive_language.py`, add clean-room `8D` octonionic Degen-norm multiplication, 3-party associator trigger `||[a, b, c]|| = 2 |sin theta_ab| ||c_perp||`, and rank-2 coherent negation filters (`I_3 - Pi_k`) over `(Accept, Reject, Abstain)`.
- **Task Q13.4 (`3->7` Fano callosal frame lock):** In `holofield/hemispheres.py`, support transmitting 3 orthogonal seed axes `(e1, e2, e4)` to deterministically reconstruct all 7 signed semantic axes (`480×` reduction) with Killing-trace metric check.
- **Task Q13.5 (Future-obligation debt, OKHAM `d = 2` scale lock, affine shift-stretch & `(tr, det)` switch):** In `holofield/evidence_ledger.py`, `holofield/wave_bus.py`, `holofield/connectome.py`, and `holofield/observatory.py`, add zero-SFU Astra debt `V = 1.5*(1 - sum p^2) + 0.21*1_{m=2}`, dyadic `d=2` reflected moment lock `Delta_2 -> 0` + `K=32` Euler–binomial damping, affine shift-stretch plasticity gating `||(S_p T_b - T_b S_p) Psi||`, and `(tr, det)` 6-regime phase-portrait telemetry (plus `ASPA` axial-core stability vs. polar flux ratio).

### 9.2 `Mote v0.5 / Tori` (`Sprint M5`, `Gate M-06`, Pre-`B1–B5`)
- **Preserve strict byte invariants:** Keep `8,192 B` active / `2,560 B` quiescent tile byte locks and the `818 KiB` (`3`-way) pinned `GA102` Tier-0 L2 control plane unchanged.
- **Task M5.1 (Lean sync):** Sync `OctonionicAgencyAndCommunicatingCells.lean` (`8` thms) into `lean/MoteInvariants/` (`21` total theorems across `2` modules), regenerate `SPEC_LOCK.json`, and verify `lake build` (`0` errors, `0` warnings).
- **Task M5.2 (Shared-operator `64`-area communicating grid + rank-1 tracts):** In `mote/column_engine.py` and `mote/fabric.py`, share one L2-resident core microcolumn operator across each cohort of distinct persistent area/mote states linked by fixed scalar + rank-1 white-matter maps (`u_{ba} v_{ba}^T`), keeping `>= 10×` parameter compression vs. separate blocks while preserving antisymmetric working registers.
- **Task M5.3 (`2`-float `(tr, det)` per-area regime switch & OKHAM `d=2` homeostat):** In `mote/column_engine.py` and `mote/growth.py`, attach two neuromodulatory floats `(tau_a, Delta_a)` per cortical area (128 floats = `512 B` total) switching shared motes cleanly across all 6 linear regimes, plus dyadic `d=2` reflected moment lock and `K=16–32` Euler–binomial tail smoothing for slow wave settling.
- **Task M5.4 (Astra epistemic-debt ATP routing & affine shift-stretch plasticity):** In `mote/pkm_router.py` and `mote/motivation.py`, charge lazy collapses/skips with `Delta V(q_eff, m)`, and gate `BF16` fast-weight plasticity by the affine shift-stretch commutator defect so flat commuting noise never burns ATP.
- **Task M5.5 (`3->7` Fano callosal seed, Born-marginal-preserving `Y`-steering & rank-2 qutrit deliberation):** In `mote/callosum.py`, `mote/bilateral.py`, and `mote/tori.py`, wire 3-seed Fano frame sync across PC #1 (`H_L`) and PC #2 (`H_R`), `Phi = 0.5` peak-slack transverse steering, 3-party associator trigger, and rank-2 coherent negation over `(Accept, Reject, Abstain)`.

---

## 10. `Sprint Q14` (`Holofield v4.7`) & `Sprint T1` (`Mote v0.8.0` 4-Stage Pipeline) — 3D-to-2D Ising Sheets, `J'-Space` GNW Cone, Unsöld/Cuboctahedral Shells, Co-Moving `NOW` & Universal ZPD DAG Cartridges (`Gates Q-16` & `T-01`)

> **Status:** Formally proven and locked in **`QCPF v1.3.0`** (`Module 21`, `21` modules / `133` total Lean `v4.14.0` theorems, `test_17` PASS). Clean-room synthesis of Li, Li, Qi & Sun (`arXiv:2612.31314v1`, Dec 18, 2026, `CC BY 4.0`), Tunguz (`alphaXiv:2612.cubic-ising-spontaneous-magnetization`, Dec 26, 2026), Zhou, Liu & Suzuki (`arXiv:2612.39689v1`, Dec 2026), Dragolich (`/universe`, Dec 2026), Orhan, Bonnasse-Gahot, Jeantin, Thual, Thirion, Cohen, Naccache & Dehaene (`arXiv:2612.38943v1`, Dec 2026), Unsöld (1927), Gu et al. (`HiPPO`, 2020), and Vygotsky (1978).

### 10.1 `Holofield v4.7` (`Sprint Q14`, `Gate Q-16`)
- **Task Q14.1 (Lean sync):** Sync `IsingLayerJSpaceAndWitnessShells.lean` (`9` thms) into `lean/HolofieldInvariants/` (`21` modules / `133` theorems), update `lakefile.lean`, `SPEC_LOCK.json`, and mirror `test_17`.
- **Task Q14.2 (`J'-space` GNW cone & reward-orthogonal Witness):** Add mean-centered unembedding projection `(W_U - mean) x`, non-negative `K=16` cone triad (`J'_content + G_generic + R_automatic`), and reward-orthogonal C2 Witness norm lock.
- **Task Q14.3 (Co-moving `NOW` skew-Padé buffer & unicursal DMN scan):** Add passive skew-symmetric `s = 0` delay line (`S - gamma E_00`) and 12-node Chartres unicursal shell scan during idle/DMN ticks.
- **Task Q14.4 (`3D->2D` Ising sheet gate, `(1,1,1)` causal stencil, Unsöld shells & `13`-node `D_3` basis):** Add anisotropic `k_z` shunt, 3-parent causal sheet stencil, `2(2l+1) = 2,6,10,14 -> 32` warp closed-shell core immunity, `13`-node cuboctahedral basis, Lee–Yang zero-mode split, and additive log-rollout + monotone ZPD DAG scheduler helper.

### 10.2 `Mote v0.8.0 / Tori` (`Sprint T1`, `Gate T-01` — Strictly After `v0.7.5-fixes` Checkpoint)
- **Strict order:** Complete all 5 audit fix categories (`A`–`E`) and pass `tests/test_v08_five_fixes.py` at checkpoint `v0.7.5-fixes` **before** integrating `Module 21` and ZPD cartridges; never weaken or skip `tests/test_v08_five_fixes.py`.
- **Task T1.1 (Lean sync):** Sync `IsingLayerJSpaceAndWitnessShells.lean` (`9` thms) into `lean/MoteInvariants/` (`3` modules / `30` theorems) and regenerate `SPEC_LOCK.json`.
- **Task T1.2 (`Module 21` integration onto repaired `v0.7.5-fixes` interfaces):** Bind Dehaene `J'-space` triad & reward-orthogonal Witness to canonical `connectome_64.py` GNW IDs (`AG`, `PCC_precuneus`, `dlPFC`, `mPFC_dmn`, `MD_thalamus`, `rIFC_stop`); add co-moving `NOW` skew-Padé executive horizon, `k_z` laminar shunt, Unsöld warp closed-shell core immunity (preserving Category A's `__syncthreads()`, unswizzled `1-way` SMEM, and `(2, 64, 128, 4)` pinned L2 buffer), `13`-node `D_3` spatial basis, Lee–Yang split on normalized `hr_16`, and 12-node unicursal DMN idle scan.
- **Task T1.3 (Universal ZPD DAG cartridge loader — `mote/zpd_curriculum.py`):** Support clean-room `Tier-A` built-in ZPD spines (`CDC`, `WHO GSED/dscore`, `Wordbank CC-BY`, `CMUDict`, `Open English WordNet`, `BabyAI`, `Crafter/Craftax`, `BEHAVIOR-1K BDDL`, `Learning Commons KG Open`, `Eedi`, `OpenSciEd 6-8`, `NNG4`, `RealAnalysisGame`, `miniF2F-lean4`, `mathlib4`/`math-graph`, `OSSU`, `ATOMIC-2020`, `ESCO/O*NET`, `Graph-of-Skills`, `SkillNet`) and external read-only SHA-256 `Tier-B` mounts (`withmarbleapp/os-taxonomy` `data/`+`schema/` only, `open-knowledge-graph`, `metacademy-content`, `conceptnet5`, `theorem-matching`). Enforce Tarjan SCC acyclicity (`|SCC| == 1`) and hard-reject `CC-BY-NC*`, `GPL-*`, `NOASSERTION`, and `NONE` datasets.
- **Task T1.4 (3-Agent `Carbon (High)` Red-Team Sweep):** Audit `git diff v0.7.0..HEAD` across (1) CUDA/L2/Memory/2-PC/Checkpoints, (2) QCPF v1.3.0/Lean/Waveguide/Homeostat math parity, and (3) Anatomy/Plasticity/ZPD/License regression guard prior to tagging `v0.8.0`.

---

## 11. `Sprint Q15` (`Holofield v4.8`) & `Sprint T2` (`Mote v0.9.0` 2-PC `86.06B` Whole-Brain Pipeline) — Post-`FP32` `4,096 B` / `1,536 B` Tiles, `BF16` *Polar Express* `MP-2S`, `Sym^3` / `2O` / `2I` Lifts, Figure-8 `SU(2)` Moose & Marr–Albus Cerebellum (`Gates Q-17` & `T-02`)

> **Status:** Formally proven and locked in **`QCPF v1.4.0`** (`Module 22`, `22` modules / `141` total Lean `v4.14.0` theorems, `test_18` PASS).

### 11.1 `Holofield v4.8` (`Sprint Q15`, `Gate Q-17`)
- **Task Q15.1 (Lean sync):** Sync `PostFP32TilesMooseLiftsAndWholeBrain2PC.lean` (`8` thms) into `lean/HolofieldInvariants/` (`22` modules / `141` theorems) + `test_19`.
- **Task Q15.2 (`BF16` *Polar Express* `MP-2S` & Self-Correcting Inverse-Sqrt):** Upgrade `holofield/spinor_muon.py` with `BF16` 4-step quintic residual inverse-sqrt, 6-step *Polar Express* Horner coefficients, Marchenko–Pastur soft-polar noise floor, unbiased Philox stochastic rounding, and `BF16` deep-loop FMA norm polish.
- **Task Q15.3 (`Sym^3`, `2O` Monomial, `2I` Galois, Figure-8 Moose, Log-Prime & `Spin(8)` Triality):** Add `Sym^3` $\mathbb{Z}_2$-faithful 4D lift, zero-multiply `2O` monomial codebook, `2I` golden Galois conjugate cancel, bi-fundamental figure-8 `SU(2)` moose links, log-prime continuous carrier bank (`531441/524288`), Raychaudhuri vorticity diagnostic, `Oct8` `Spin(8)` triality pairing, and prior-likelihood surprise retention.

### 11.2 `Mote v0.9.0 / Tori` (`Sprint T2`, `Gate T-02` — 2-PC `86.06B` Whole-Brain Target)
- **Preserve all `70` `v0.8.0` tests & `tests/test_v08_five_fixes.py` unchanged.**
- **Task T2.1 (Lean sync):** Sync `PostFP32TilesMooseLiftsAndWholeBrain2PC.lean` (`8` thms) into `lean/MoteInvariants/` (`4` modules / `38` theorems).
- **Task T2.2 (Opt-in `v2` Post-`FP32` Tile Mode):** `4,096 B` (`16 B/n`) active tile (`k_active = 512` inside `GA102` pinned L2, `BF16x4` + 1-pass FMA polish + `24-bit` lossless `NF4` + `8-bit` `d_omega`) and `1,536 B` (`6 B/n`) lossless quiescent warm tile (`512 + 1365 * 1536 = 2 MiB` exact!). Fits **`17.08B`** live on existing 2 PCs (`\$0`) and **`86.06B`** whole brain on upgraded 2 PCs (`4 × RTX 3090` + `256–384 GB` RAM).
- **Task T2.3 (`69.03B` Marr–Albus 4-Claw Sparse Cerebellum):** Add procedural `C(64, 4) = 635,376` granule expansion (`0 B` mossy weights, `2 B/cell` Purkinje/Golgi NF4 storage) replacing the `50M`-neuron stub on PC #2.
- **Task T2.4 (Moose Links, `Sym^3`/`2O`/`2I` Lifts, Log-Prime Carriers, Prior-Ratio Witness & `EFMW-CI-001` Functional Evaluation):** Add `8 B` `SU(2)` bi-fundamental tract links (`hep-th/0104005` figure-8 moose), `Sym^3` readout, `2O` zero-multiply cold rotation codebook, log-prime continuous carriers, prior-baseline Witness log-ratio surprise, and `C0–C6` non-consciousness functional ablation harness.

---

## 12. Unified `QCPF v2.0.0` Handoff — **`Holofield v5.0.0`** (`Gates Q-18 & Q-19`) & **`Mote v1.0.0`** (`Whole-Brain Substrate 1.0`)

### 12.1 `Holofield v5.0.0` (`24` Modules / `155` Lean Theorems)
- **Lean sync:** Sync both `OzakiGramFreeGenomicTernaryAndGodement.lean` (`8` thms) and `HypergridPascalGrayAndAnchoring.lean` (`6` thms) into `lean/HolofieldInvariants/` (`24` modules / `155` theorems).
- **Attribution:** Add thank-you to **Νίκος Μπούκας (`@MpoukasNikos`, `https://x.com/MpoukasNikos`)** next to `@cirnosad` in `README.md`, `NOTICE`, and paper.
- **Kernels:** Gram-free `BF16` Lie-group `MP-2S` + Step-1 symmetric 2-GEMM `BF16` Ozaki *Polar Express*; `4D` `SU(2)` Godement callosal interchange & zero-bias `[Maybe Spinor]` sparse `WaveBus` (`8×` reduction); Naturality-Prism 1-shot categorizer & split-surprise trigger; `2K - 1` Hypergrid `canonChain2` router anchor skeleton; Pascal Lax Gray causal stream fusion (`n -> m` zero-shock growth) & clamped lower-triangular PL shear.

### 12.2 `Mote v1.0.0` (`6` Modules / `52` Lean Theorems — `86.11B` Whole-Brain Substrate `1.0`)
- **Preserve `tests/test_v08_five_fixes.py` completely unchanged.**
- **Lean sync & Attribution:** Sync Modules 23 & 24 into `lean/MoteInvariants/` (`6` modules / `52` theorems); add **Νίκος Μπούκας (`@MpoukasNikos`, `https://x.com/MpoukasNikos`)** next to `@cirnosad` in `README.md`, `NOTICE`, and `ARCHITECTURE_MASTER_PLAN.md`.
- **Dual/Hybrid `2 MiB` Warm Slab Engine + `6-bit` Cerebellum:** Support `v2_post_fp32` (`1,536 B`, `1,365` Motes), `v3_genomic_ternary` (`768 B`, `3.0 B/n`, `2,730` Motes exact), and `v3_hybrid_pfc_nf4`, plus `cerebellum_mode="sparse_ternary_6bit"` (`0.75 B/cell`, `48.22 GiB` for all `69.03B` cells).
- **Optimizer, Callosum, Router, Growth & 5-Rung Live Scale Bench:** Gram-Free + Step-1 Ozaki plasticity; `4D` Godement sparse `Ch1` RPC; Naturality-Prism category split triggers; `2K - 1` Hypergrid `ProductKeyThalamicRouter` (`canonChain2` depth-2 bootstrap + `V_2` novelty); Pascal Lax Gray neurogenesis stream fusion & source-positive ZPD DAG validator; live 5-rung benchmark (`2.2B -> 6.4B -> 19.1B -> 86.11B Genomic [128 GiB] -> 86.11B Full-NF4 [192 GiB]`) + 3-agent `Gemini Carbon (High)` red-team audit.

---

## 13. Unified `QCPF v2.1.0` Pre-Launch Booster Handoff — **`Holofield v5.1.0`** (`Sprint Q17`, `Gate Q-20`) & **`Mote v1.1.0`** (`Whole-Brain Substrate 1.1`)

> **Status:** Formally proven and locked in **`QCPF v2.1.0`** (`Modules 25 & 26`, **`26` modules / `167` total Lean `v4.14.0` theorems**, `22/22` tests PASS). Clean-room synthesis of Schreiber, Sati, Giotopoulos, Golub, Khavkine & Kallel (*The I8 Project* `github.com/SchreiberUrs/I8-project`, `CC0-1.0` Public Domain; `arXiv:2601.03150v2`, *J. Geom. Phys.* 232:106057; `arXiv:2611.41736`; `arXiv:2612.02591`; `arXiv:2612.42312v1`; *SIGMA* 22:124 — universal finite-algebraic, packing, stability, cubature, Hopf `S^3 × S^3 -> S^4`, `MinCyc S^4`, and finite-jet mechanisms only; zero 11D-SUGRA/M-brane/anyon physics claims).

### 13.1 `Holofield v5.1.0` (`Sprint Q17`, `Gate Q-20`)
- **Lean sync:** Sync `HalfAddressZeroCarryAndPlasticitySafety.lean` (`8` thms) and `QuaternionicHopfMinCycAndFermatJetRing.lean` (`4` thms) into `lean/HolofieldInvariants/` (`26` modules / `167` theorems) + mirror `test_21` & `test_22`.
- **`holofield/spinor_math.py`:** Zero-SFU bilateral quaternionic Hopf `S^3_L × S^3_R -> S^4` (`quaternionic_hopf_s4`), zero-SFU Poincaré-ball `MinCyc S^4` single-pole vacuum-pinned loop map (`poincare_mincyc_s4`), Witt orthogonal double-shear (`witt_double_shear`), and division-free adjugate multi-path router (`adjugate_route`).
- **`holofield/hemispheres.py` & `holofield/wave_bus.py`:** `A-Positive` augmentation-ideal DC vacuum guard (`P = I - e`), `Real-Branch` transport-before-averaging bilateral callosal merge, and 84-node 3-warp exact degree-7 `Δ_5` simplex cubature (`simplex5_cubature84`).
- **`holofield/spinor_muon.py`:** `Start-Frozen` regulated-adapter parity guard, `FP-Resolvent` `h^2 != 0`-tolerant implicit gradient (`-y D_dot y`), `16,384`-MAC pre-accumulation `L1` overflow guard, and base-`2^{32}` packed modular right-inverse rank certificate (`certify_modular_right_inverse`).
- **Gate `Q-20`:** Confirm `20/20` Phase-6 gates PASS inside `GA102` L2 budget, update docs/citations (keeping `@cirnosad` & `@MpoukasNikos`), tag & release `v5.1.0`.

### 13.2 `Mote v1.1.0` (`Whole-Brain Substrate 1.1` — Pre-Launch Tori Booster)
- **Strict isolation & baseline lock:** Baseline `v1.0.0` (`59599a7`); preserve `tests/test_v08_five_fixes.py` (`0`-byte diff vs. `v0.7.5-fixes`).
- **Lean sync:** Sync Modules 25 & 26 into `lean/MoteInvariants/` (`8` modules / `64` zero-`Mathlib` theorems).
- **`mote/nf4.py` (`v3` Codec Bottleneck Fix):** Replace forced `.cpu()`, 5D `argmin`, and 6-way `int64` `% 3` divisions with device-native Half-Address Split `27 + 27` (`3-tap` lo/hi) LUTs, `7`-threshold `NF3` quantization, and offset-balanced unsigned `{0, 1, 2}` zero-carry ternary MACs + `16,384`-MAC `L1` guard (targeting `>= 10–20×` speedup over `8.4 MB/s` while keeping bit-exact `320 + 384 + 64 = 768 B` wire format!).
- **`mote/cortical_plasticity.py` & `mote/slab_pager.py`:** `Start-Frozen` regulated-adapter parity guard at warm/quiescent boundaries + `Wit-Product` `<=36`-slice suffix-checkpoint streaming verification fold.
- **`mote/callosum.py` & `mote/phase1_cluster.py`:** Bilateral Quaternionic Hopf `S^3_L × S^3_R -> S^4` callosal readout, `Real-Branch` transport-before-averaging merge, Poincaré `MinCyc S^4` single-pole vacuum pin, `A-Positive` DC vacuum guard, and 84-node 3-warp exact degree-7 `Δ_5` cubature inside `Claustrum_GNW` (`area_id=43`).
- **`mote/zpd_dag.py` & `mote/pkm_router.py`:** Feedback-safe weighted termination rank `N = deg + 2*wt`, division-free Fermat-`65537` CSR truncated jet-ring Cauchy product, `24`-bucket Clifford grade-phase sandwich helper, and base-`2^{32}` modular right-inverse rank certificate.
- **Verification & Release:** `tests/test_v11_i8_cqts_booster.py`, full `unittest` + `zpd-validate` + `scale-bench` (confirming `v3` speedup, `>10 kHz` `k_active=512` tick rate, all 5 rungs intact, `0`-byte diff on `tests/test_v08_five_fixes.py`), tag & push `v1.1.0`.

---

## 14. `QCPF v2.2.0` Final Pure-Kernel Lock & **`Mote v1.2.0`** Integration Handoff (`Module 27`)

- **Pure-Kernel Verification:** Zero `native_decide` across all `27` Lean `v4.14.0` modules (`175` theorems), live `#print axioms` verification (`{propext, Quot.sound, Classical.choice}` only), and unified full-stack benchmark (`benchmarks/bench_qcpf_full_stack.py`).
- **New `Module 27` Primitives (`BiphasicCombinatorTesseractAnd3DLaminarVorticity.lean`, `8` thms):** 4D combinator tesseract on `S^3`/Clifford torus `T^2` (`{S,B,C,I}` vs `+K`), `O(|t|)` finite `S`-algebra productive-arbor soundness, 2D-vs-3D vortex-stretching dichotomy, SOS viscous absorption floor (`C4*E*Y <= nu^4`), eigenframe Krylov chirality bounds, and V4 Lamb-vector/helicity soliton-steering ellipse.
- **Thanks:** Special thanks to **[@cirnosad](https://x.com/cirnosad)** and **Νίκος Μπούκας ([@MpoukasNikos](https://x.com/MpoukasNikos))** for breadcrumbs across `QCPF`, `Holofield`, and `Mote`.
