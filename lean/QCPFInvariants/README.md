# QCPFInvariants (Lean 4.14.0)

Self-contained, zero-`Mathlib`, machine-checked algebraic invariant proofs for **QCPF** (`Apache-2.0`, `Copyright 2026 Michael Rainwater`). Every module clears denominators into exact integer, natural-number, quaternionic, or Gaussian-integer polynomial identities—compiling offline in `< 3 seconds` with zero `sorry`, zero `admit`, and zero `axiom`.

| Module | Theorems | Certified Invariants |
| :--- | :---: | :--- |
| `SU2CayleyNorm.lean` | `4` | Euler 4-square norm conservation (`qmul_normSq`), zero-SFU Cayley rotor unit-sphere invariance (`cayley_rotor_normSq`, `cayley_step_preserves_scaled_norm`), and right `U(1)` Hopf fiber invariance (`hopf_fiber_normSq`). |
| `JointNullspace.lean` | `5` | `AlphaEdit` rank-1 nullspace zero-interference (`alphaedit_zero_interference`) and Dual `GradMax` exact Step-0 zero-shock birth (`dual_gradmax_zero_step0_shock`). |
| `RNSClockPeriod.lean` | `3` | Exact odd-prime clock product and LCM (`111,546,435`) and full CRT collision-freedom across `[0, 111,546,435)` (`rns_crt_collision_free`). |
| `GudermannianBridge.lean` | `2` | Zero-SFU Gudermannian–Cayley `H^3 -> SU(2)` unit-norm identity (`gc_cayley_normSq`) and strict positive tree-depth bound under `c||y||^2 <= 0.995` (`gc_positive_depth_clamp`). |
| `CnoidalQuadrature.lean` | `8` | Zero-SFU stereographic quadrature, particle–wave quadrature circle & endpoint annihilation, `(3,4,5)/64` fork rail, and single-division radial scale cubic residual & global `[0.04, 1.0]` interval trapping. |
| `DarkSectorAndHolonomy.lean` | `6` | Exact Hopf `S^3 -> S^2` norm law, `Z_2` sign & right `U(1)` fiber erasure, non-Abelian Cayley commutator, closed-loop non-identity holonomy, and Jia `|theta| <= pi/2 < pi` cone clamp. |
| `CompetingHazardAndQQ.lean` | `5` | Positive abstention floor (`Lambda >= g0 > 0`), 3-channel simplex conservation & schedule-invariant Born odds, zero-SFU cubic survival bounds, universal sub-unit Lüders `QQ == 0`, and non-trivial cue-order asymmetry witness. |
| `BilateralSheafAndBAC.lean` | `7` | Two-sided `SU(2)` callosal sheaf norm preservation, `Z_2`-invariant event-boundary overlap, Korobochka `4g_2 = g_1^2` covariant square completion (+ `g_2 = 0` counterexample), Meissner `4x` locked vs. antiphase screening, L5 BAC zero-hallucination, and `GABA_B` fork-shunt bounds. |
| `FLINTAndIkedaStencils.lean` | `3` | `FLINT` event Householder norm preservation & exact involution, plus Ikeda odd-stencil symmetry canceling 1st-order phase-gradient drift. |

**Total:** `9` modules, `43` theorems (SHA-256 digests and theorem inventory locked in `SPEC_LOCK.json`).

## Build & Verify Offline

```bash
cd lean/QCPFInvariants
lake build
```
