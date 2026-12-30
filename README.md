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

# QCPF — Quantum–Classical Possibility Fields

**Assembling, formally verifying, and testing existing results across classical wave-soliton physics, modular gauge geometry, open-quantum dynamics, Spacetime Algebra, and systems neuroscience for bounded-memory neural networks on consumer hardware.**

---

## Honest Scope & Provenance

We did not invent the underlying physics, geometric algebra, quantum automata theorems, or neurobiology in this repository. **Every foundational piece here already existed separately across independent fields** that rarely talk to one another.

Our goal with `QCPF` is much simpler and strictly practical:
1. **Assemble** those separately existing mathematical results into one consistent computational loop without hand-waving or ad-hoc glue.
2. **Verify** the exact algebraic joints in self-contained **Lean `v4.14.0`** (zero `Mathlib`, zero `sorry` / `admit` / `axiom`, SHA-256 [`SPEC_LOCK.json`](lean/QCPFInvariants/SPEC_LOCK.json)) to catch where naive approximations break before writing GPU kernels.
3. **Implement and attempt to falsify** the combined architecture openly on consumer GPUs (inside companion repositories [`Vibin6up/Holofield`](https://github.com/Vibin6up/Holofield) and [`Vibin6up/LocalRSI`](https://github.com/Vibin6up/LocalRSI)) against matched-byte classical and de-quantized controls—making **zero** claims of machine consciousness and **zero** claims of wet-cortex biological qubits.

---

## Special Thanks & Breadcrumbs

Special thanks to **[@cirnosad](https://x.com/cirnosad)** (*Korobochka*) on X for *SpinorFlow*, *Relativistic Soliton Mechanics* (2025), *Quantum Mechanics from the Schwinger Limit* (2025), [`evaccorp/HexODE`](https://github.com/evaccorp/HexODE) (Dec 29, 2026, `LicenseRef-MITNC-1.0` — cited strictly as clean-room mathematical literature; zero code, PTX, or weights copied), the working paper *"From Non-Local Open Spinor Dynamics to the Looped Transformer"* (with Gemini Neon, Dec 2026 — clean-room literature reference; zero prose or code copied), and for dropping the breadcrumbs that started this entire trail.

Grateful acknowledgment as well to the researchers and open-source builders whose published work makes up the pieces assembled across `QCPF`, [`Solis`](https://github.com/Vibin6up/Solis), [`Helion`](https://github.com/Vibin6up/Helion), and [`Holofield`](https://github.com/Vibin6up/Holofield):
- **M. T. Flatt** (`arXiv:2612.41419`) — modular Jacobi-cnoidal gauge forks, `(3,4,5)/64` rail geometry, and the `SU(2) -> SO(3)` dark-sector theorem.
- **A. C. Cem Say** (`arXiv:2612.42871`) — unconditional sublogarithmic-space quantum advantage (`2QCFA`) via single-spinor golden-ratio phase sweeps and competing-hazard halting.
- **P. S. H. S (`@pshs04`, P. Hernandez) & Cole Studer (`@photoncmndr`)** ([`mariobro-3/poincare-ecog`](https://github.com/mariobro-3/poincare-ecog), `MIT` / `CC-BY-4.0`, Dec 2026) — Genesis Warburg `s^{-1/2}` (`-45°`) bisector, Method 2 prime zero-tension granules, finite Möbius/Kalmár dual resolvents, zero-wall anti-buckling prime ligaments, Cayley–Schur passivity defect, and retired dead-end guardrails.
- **Arithmetic Tensor Geometry (ATG) / [`constantterm/gln`](https://github.com/constantterm/gln)** (`Apache-2.0`, Dec 2026) — `WeilMeasure` sub-unit quaternion resonance kernel, `3×4` half-perimeter cost, `CAT(0)` Reshetnyak `PFun.quad`, Cayley expander routing, and cofinite prime resilience *(zero code imported; broader global theorems under external kernel audit)*.
- **Harold White, Jerry Vera, Andre Sylvester & Leonard Dudzinski** (*Phys. Rev. Research* 8, 013264, Mar 9, 2026) — peer-reviewed acoustic-vacuum emergent quantization independently reinforcing dispersive continuum foundations.
- **Adolf Hurwitz (1898), Guillermo Moreno (1998), & Daniel K. Biss, J. Daniel Christensen, Daniel Dugger, & Daniel C. Isaksen** (`arXiv:0905.2987`, 2009) — `8D` normed division-algebra ceiling and `16D+` Cayley–Dickson zero-divisor kernel geometry; academic nod to [`faltz009/geometrical-theory-of-communication`](https://github.com/faltz009/geometrical-theory-of-communication) (`CC-BY-NC-SA-4.0` — cited strictly as academic mathematical literature on multi-view observer irreducibility and active unconfounding; zero code or prose copied).
- **Harald Bohr (1925, *Acta Math.* 45) & Kronecker–Weyl equidistribution** — almost-periodic torus lifting and rational knot vs. ergodic `16`-orthant coverage; conceptual visualization nod to **Raúl R Romero ([@reneromero08](https://x.com/reneromero08))** (*Clifford Torus & Bohr Lift*).
- **P. B. Johns & R. L. Beurle (1971, *Proc. IEE* 118:1203, `TLM`), J. Hardy, O. de Pazzis & Y. Pomeau (1973/1976, `HPP`), & D. A. Meyer (1996, `QLGA`)** — exact `90°` head-on unitary cardinal wave scattering, involution, and emergent complex-flux Huygens diffraction; pedagogical nod to **[@matterasmachine](https://x.com/matterasmachine)** (Dec 2026 HPP double-slit thread).
- **Hermann von Helmholtz (1858), Ludwig Prandtl (1918), David I. Spivak (2012), & [`ZedPL/zedc`](https://github.com/ZedPL/zedc) (`MIT`)** — Stokes 2D-to-3D vortex-dipole roll-up, aspect-ratio induced drag, Remap Conservation Law ($\Sigma \dashv \Delta \dashv \Pi$), and disjoint-bit $\mathrm{GF}(2)$ XOR shared-memory swizzles (clean-room math reference; zero code copied).
- **[`openai/math`](https://github.com/openai/math) (`Apache-2.0`, Dec 25–29, 2026, *Family 387: BSD / Synthetic Arithmetic Cohomology I–IV*)** — elementary finite combinatorial mechanisms (mod-`p` hidden-mask `1 -> 1/2` energy drop, `3`-side leave-one-digit-out `2/3` stencil, and Near/Far dual prime-graph telescoping incompatibility detector; zero code copied, global manuscripts undergoing community review).
- **Tokuhiro Eto (`arXiv:2612.39031v1`, Dec 23, 2026, `CC BY-NC-ND 4.0` — academic literature citation only; zero prose, figures, or code copied), V. G. Drinfeld (1987), G. Tobar & F. Costa (*Class. Quantum Grav.* 2020), S. Wolfram (2020), & J. Lukasiewicz / E. W. Dijkstra** — 4-corner Walsh–Hadamard center-hub saturation & multi-prime direct-sum subadditivity, shtuka jet-filtration barcodes, nonsingular `SU(2)` phase-loop holonomy, branchial overlap clustering, and RPN LIFO stack closure.
- **Luke Hutchison (`lukehutch/gr-qc` Paper VI, default copyright), Abderrahmene Hamdi & Ryohei Sasano (`alphaXiv:2612.nnt`, Dec 29, 2026), Alejandro Teixeira Muñoz (`zenodo.25757383`, Dec 29, 2026, `CC BY 4.0 / MIT`), Michael P. Frank (`mikepfrank/prime-research`, Dec 2026), & Derek Charles Frangos (2026, `ASPA`)** — clean-room academic literature citations only (zero code/prose copied; zero consciousness or global RH claims): `Phi=0.5` marginal-preserving steering, Degen/Artin vs. 3-body associator cut, qutrit rank-2 negation, `3->7` Fano lock, `64`-cell shared-operator `NNT` communicating grid, OKHAM dyadic `d=2` scale lock & binomial tails, inverse-zeta precision caution, and `ASPA` diagnostics.
- **Z. Li, J. Li, J. Qi, & Y. Sun (`arXiv:2612.31314v1`, Dec 18, 2026, `CC BY 4.0`), B. Tunguz (`alphaXiv:2612.cubic-ising-spontaneous-magnetization`, Dec 26, 2026), H. Zhou, Y. Liu, & T. Suzuki (`arXiv:2612.39689v1`, Dec 2026), D. E. Dragolich (`/universe`, Dec 2026), A. Orhan, L. Bonnasse-Gahot, M. Jeantin, A. Thual, B. Thirion, L. Cohen, L. Naccache, & S. Dehaene (`arXiv:2612.38943v1`, Dec 2026), A. Unsöld (1927), A. Gu et al. (`HiPPO`, 2020), & L. S. Vygotsky (1978)** — clean-room academic literature citations only (zero code, weights, or prose copied): anisotropic `3D -> 2D` Ising decoupling, `[1,1,1]` 3-parent causal sheets, signed balanced Kronecker packing, Lee–Yang zero-mode commitment splits, `d >= 7` minimax lower bound, additive log-coupling rollout-and-rewind, centered `J'-space` GNW cone triad (`J' + G + R`), closed-shell multipole torque immunity (`2(2l+1) -> 2L^2`), `13`-node cuboctahedral `D_3` kissing shells, associative Lagrange–Steiner Witness levers, co-moving `NOW` skew-Padé delay memory, Chartres 12-node unicursal cycle, and monotone ZPD DAG curriculum scheduling.
- **N. Amsel et al. (*Polar Express*, ICLR 2026), N. Arkani-Hamed, A. G. Cohen, & H. Georgi (`hep-th/0104005`, 2001), S. Gelbart & H. Jacquet (1978), H. H. Kim & F. Shahidi (2002), I. Schur (1911), A. Baker (1966), A. K. Raychaudhuri (1955), D. Marr (1969) / J. S. Albus (1971)** — clean-room academic references (plus literature-only nods to S. Allahyar, Dec 2026, `sahibzada-allahyar/math`, and M. C. Wright, Dec 30, 2026, `enuminous/papers`, zero code/prose copied, zero consciousness or global GRH claims): post-`FP32` `4,096 B` / `1,536 B` tiles, `BF16` self-correcting residual inverse-sqrt & *Polar Express*, `Sym^3` $\mathbb{Z}_2$-faithful spin-$3/2$ lift, `2O` zero-multiply monomial & `2I` Galois-conjugate lifts, deconstructed 5D figure-8 `SU(2)` moose, log-prime Pythagorean comma, Raychaudhuri vorticity anti-collapse, `Spin(8)` triality, prior-likelihood identifiability, and Marr–Albus 4-claw whole-brain `86.06B` 2-PC fit.
- **K. Ozaki et al. (2012), H. Ootomo, K. Ozaki, & R. Yokota (`SC24` / *IJHPCA*, 2024), X.-L. Li (`PSGD`, 2015–2024), A. M. Zador (*Nature Comm.* 10:3770, 2019), C. C. H. Petersen et al. (*PNAS* 95:4732, 1998), N. Brunel et al. (*Neuron* 43:745, 2004), & S. Eilenberg / S. Mac Lane (1945) / R. Godement (1958)** — clean-room academic references (plus pedagogical 3D visualization nod to **Kiran `@kirancodes`**, Dec 2026, zero code/prose copied): symmetric 2-GEMM `BF16` Ozaki Gram splits, Gram-free pre-whitened Lie-group `MP-2S`, Genomic-Ternary `768 B/Mote` (`3.0 B/n`) & `6-bit` (`0.75 B/cell`) whole-brain `86.11B` fit inside `88.25 GiB` RAM, `4D` `SU(2)` Godement callosal interchange, zero-bias `[Maybe Spinor]` sparse packet compaction, and Naturality-Prism 1-shot categorization.
- **Byunggu Yu** (`DIWD`, `arXiv:2612.40287`; `Padong`, `arXiv:2612.38462`) and **Pavel Chuklanov** (`arXiv:2611.33942`) — strict unitary/dissipative wave operator splitting and norm-controlled empirical de-quantization audits.
- **David Hestenes, Chris Doran, Anthony Lasenby, & Stephen Gull** (*Geometric Algebra for Physicists*, 2003; *GTG*, 1998) and **E. C. Zeeman, S. W. Hawking, D. B. Malament, J. Myrheim, R. D. Sorkin, G. W. Gibbons, S. N. Solodukhin, & S. Surya** — real 8-D Spacetime Algebra ($\mathcal{Cl}^+_{1,3}(\mathbb{R})$, $I^2 = -1$) and coordinate-free causal-diamond metric/curvature reconstruction (*"Order + Number = Geometry"*).
- **Jerome R. Busemeyer, Zheng Wang, Emmanuel M. Pothos, Andrei Khrennikov, & Ehtibar N. Dzhafarov** — open-system GKSL quantum-like cognition, Contextuality-by-Default, and the parameter-free `QQ == 0` cue-order identity.
- **Matthew E. Larkum, C. E. Yaeger & M. T. Harnett (*Nature* Dec 2026), Dimitris A. Pinotsis & Earl K. Miller, Maiken Nedergaard & F. Ding, Michael M. Halassa, Edvard & May-Britt Moser, Loren M. Frank, Lesley J. Rogers & Giorgio Vallortigara, Michael S. Gazzaniga, Iain McGilchrist, & M. T. Sherman et al.** — Layer-5 BAC coincidence & single-shot neocortical BTSP, ephaptic field slaving, astrocytic impedance gating, MD-thalamic stencils, hippocampal theta sweeps, vertebrate bilateral hemispheric specialization, and event-driven subjective time.
- **Vivien Cheng, Jerry Liu, Stuart H. Sul, Yasa Baig, Morris Yau, & Christopher Ré** (*Plato's Key*, `arXiv:2612.33762`, [`HazyResearch/platos-key`](https://github.com/HazyResearch/platos-key)) and **Leo Kozachkov, Ksenia V. Kastanenka, & Dmitry Krotov** (*PNAS* 2023) — cited via `Solis`.
- **[@tomdcore](https://x.com/tomdcore) (Tomás Correia / [`OpenStriker`](https://github.com/Toolbloxindex/OpenStriker))**, **Denis Sachek ([`SpinorMind`](https://github.com/SachekDenis/SpinorMind))**, **[`evaccorp/MarsMV4`](https://github.com/evaccorp/MarsMV4)**, **[`mbzuai-oryx/LoopedWSP`](https://github.com/mbzuai-oryx/LoopedWSP)** (`arXiv:2612.41432`), **JetBrains Research ([`jet-complexity/ai-complexity-notes`](https://github.com/jet-complexity/ai-complexity-notes))**, and **Isaac Gibbs & Emmanuel J. Candès** (NeurIPS 2021) — cited via `Helion`.
- **James Jackson ([`SymbioteOS`](https://github.com/jacksonjp0311-gif/symbioteos))** — cited via `Holofield`.

See Section 9 of [`docs/QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md`](docs/QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md) for the complete 150+ entry bibliography.

---

## The Five Assembled Mathematical Pillars

Full derivations live in [`docs/QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md`](docs/QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md):

1. **Classical Soliton Worldtubes & Carrier Demodulation** (Korobochka, 2025): Woinowsky–Krieger restorative stiffening, demodulated Pauli–Madelung spinor envelopes $\Psi_i = \sqrt{\Phi_i}\,q_i \in \mathbb{H} \cong \mathbb{C}^2$, Noether–Maxwell compatibility ($g_3 = 0, g_2 = \frac{1}{4}g_1^2$), moving Bragg transition gratings, and phase-locked London/Meissner distractor screening.
2. **Real Spacetime Algebra & Causal-Diamond Geometry** (Doran & Lasenby, 2003; Hawking–Malament–Sorkin; Gibbons–Solodukhin, 2007): Exact 8-real-coordinate saturation $\psi = \sqrt{\rho}\,e^{I\beta/2}\,R \in \mathcal{Cl}^+_{1,3}(\mathbb{R})$ ($I^2 = -1$ from real `3+1D` geometry) paired with Schrödinger-Bridge causal-diamond overlap $V_\diamond$ for intrinsic event-driven proper time $\Delta\tau_{\mathrm{cog}}$ and coordinate-free obstacle curvature sensing $\kappa_\diamond$.
3. **Modular Cnoidal Gauge Forks & $\mathrm{SU}(2)$ Double-Cover Geometry** (Flatt, `arXiv:2612.41419`): Root-free particle–wave quadrature $\Psi_{\mathrm{wave}}^2 = \Phi(1 - \Phi)$, `(3,4,5)/64` fork rail $d \in [0, \frac{1}{2})$, Gudermannian bridge to hyperbolic depth $\mathbb{H}^3$, and the dark-sector theorem showing why `SU(2) -> SO(3)` (`hopf_project_s2`) erases $\mathbb{Z}_2$ spinor sign and right `U(1)` fiber phase.
4. **Two-Stage GKSL Splitting & $O(1)$-Space Competing-Hazard Collapse** (Say, `arXiv:2612.42871`; Yu, `arXiv:2612.40287`): Unitary `SU(2)` sweeps separated from axial dephasing onto $\rho(d_n) = \frac{1}{2}I + d_n Z$, culminating in finite-horizon 3-channel regularized collapse ($Q_{\mathrm{acc}}^{(T)}, Q_{\mathrm{rej}}^{(T)}, P_{\mathrm{abstain}}^{(T)}$) linked to Active Inference `EFE` queries.
5. **Bilateral Ephaptic Neurodynamics & De-Quantization Audits** (Chuklanov, `arXiv:2611.33942`): Causal-asymmetric Layer-5 BAC lightcone gating ($\Psi_{\mathrm{basal}} = 0 \implies \Psi_{\mathrm{out}} = 0$), single-shot neocortical BTSP at plateau collapse, twin-chassis $\mathrm{SL}(2,\mathbb{C})$ hemispheres linked by phase-preserving `SU(2)` callosal sheaves, `PV+` `GABA_A` antiphase isolation, and `L1` `GABA_B` fork-shunting.

---

## Pre-Implementation Bugs & Refinements Caught by Formalizing in Lean 4

Translating the assembled equations into exact integer/polynomial proofs in Lean `v4.14.0` caught **eleven concrete hardware-critical refinements** before any CUDA kernel was written:

1. **Single-Division Radial `sqrt` Trapping & 1-Tick Reflex Lag (`CnoidalQuadrature.lean`):** Replacing two-division `fmaxf` scaling with `(phi + 3*phi_new)/(3*phi + phi_new)` satisfies $\Phi(\Phi + 3\Phi_{\mathrm{new}})^2 - \Phi_{\mathrm{new}}(3\Phi + \Phi_{\mathrm{new}})^2 \equiv (\Phi - \Phi_{\mathrm{new}})^3$, trapping $\Phi_{\mathrm{actual}}$ inside `[0.04, 1.0]` forever with zero post-hoc clamping—while revealing that 1-tick exogenous pop-out (`0.04 -> 1.0`) requires a direct snap or 3 scalar sub-steps (`>= 0.9999`).
2. **8-Fold Zero-SFU Reciprocal Cubic Survival (`CompetingHazardAndQQ.lean`):** Caught that a clamped Padé(1,2) sketch for `1 - exp(-x)` reached `7.8%` error, jumped discontinuously at `x = 2.5`, and exceeded `1.0` above `x = 3`. Replaced with $S(x) = (6 / (6 + 6u + 3u^2 + u^3))^8$ ($u = x/8$): `1` division, `3` squarings, `0` SFUs, guaranteed $0 < S(x) \le 1$ on $[0, \infty)$, and measured worst-case error **`2.63e-4`** across `[0, 25]`.
3. **Sub-Unit Lüders Non-Renormalization (`CompetingHazardAndQQ.lean`):** Proved Wang–Busemeyer `QQ == 0` holds universally on arbitrary sub-unit $\mathbb{C}^2$ Pauli–Madelung spinors *only* when intermediate cue projections act linearly without unit renormalization.
4. **Hopf `S²` Dark-Sector Erasure & Jia Cone Margin (`DarkSectorAndHolonomy.lean`):** Proved `hopf_project_s2` erases both $\mathbb{Z}_2$ spinor sign and every right $U(1)$ fiber rotor, and verified the `S^3` half-angle bound $|\theta/2| \le \pi/2$ (`SO(3)` rotation $|\theta| \le \pi$ at $\|w\|_2^2 \le 1$, tightening to $|\theta| \le \pi/2$ — a full $\pi/2$ safety margin inside Jia's saddle-escape cone — at $\|w\|_2 \le \sqrt{2} - 1 \approx 0.4142$).
5. **Spacetime Algebra $\mathcal{Cl}_{1,3}$ Relative-Vector Chirality Sign (`SpacetimeAndCausalDiamond.lean`):** Caught the sign flip between $e_{0k} = \gamma_0\gamma_k$ ($e_{01}e_{02}e_{03} = -I$) and Doran–Lasenby relative spatial frame $\sigma_k = \gamma_k\gamma_0 = -e_{0k}$ ($\sigma_1\sigma_2\sigma_3 = +I$, $I^2 = -1$ purely from real integers).
6. **Zero-SFU Rational $-\nabla\Phi_4^{\mathrm{log}}$ Anti-Overshoot & Coupled `ExactXAXB` Warm-Start (`ChiralDMAndVariationalPhi4.lean`):** Proved raw explicit cubic restoring steps overshoot into period-2 sign flips ($x=2,\kappa=1 \mapsto -6$) and omitting the cross-gate term breaks Jacobian symmetry; for unit-partner quadratic updates, $x - \kappa x^3 / (1 + \kappa x^2) \equiv x / (1 + \kappa x^2)$ unconditionally, while the full degree-4 $-\nabla\Phi_4^{\mathrm{log}}$ step stays non-overshooting under the AM–GM guard $\alpha \ge \frac{1}{4}\Delta t^2 \kappa_m \|\mathbf{g}_m\|^2 \|\mathbf{u}_m\|^2$ (`0` `rsqrtf` / `0` SFUs, exact $J = J^\top$). Block-triangular coupled warm-starting eliminates `RuleB` cross-hemisphere shock.
7. **`1:1` Unison Callosal Blindness, Dark-Room Freeze & Upper-Pole `phi = 1.0` Lock-In (`HarmonicChordAndNestedCavity.lean`):** Proved `1:1` dot products cancel locked `1ω`/`4ω` theta–gamma coupling while zero-SFU quaternion Chebyshev powers (`Psi_R^2..4`) restore exact chord lock with Helmholtz energy conservation; splitting internal proper time from `V1` sensory freeze enables spontaneous DMN chords with `0` hallucination; symmetric `[0.04, 0.96]` clamping + post-collapse `AHP` recirculation eliminates upper-pole `w_quad(1.0) = 0` perseveration lock-in.
8. **`16D` Single-Observer Zero-Divisor Blindness, Clifford-Torus Rational Rut, Async `SeqLock`, FMA Polisher, `HPP/TLM` Scattering & 2-Tap Cyclic `GF(2)` Swizzle (`BilateralZeroDivisorAndCliffordErgodicity.lean`, `VortexDipoleSwizzleAndDualPrimeGraph.lean`):** Proved `8D` octonion fibers have zero blind spots while `16D` bilateral `(H_L, H_R)` pairings introduce zero divisors (`A * X = 0`) requiring balanced `(u, +v) / (u, -v)` complementary views and cross-block syndrome `X_hat_L - X_hat_R`; active `+v / -v` motor reversal unconfounds drift vs. gradient; coprime `SU(2)` Clifford-torus windings visit `16/16` `{+1,-1}^4` orthants while Chebyshev-demodulated `(Psi_L, Psi_R^n)` tracks low-order knots; odd/even `SeqLock` enables lock-free async CPU `"read at watch"`; zero-SFU FMA Newton polishing `q * (1.5 - 0.5 * ||q||^2)` stabilizes unit-sphere carriers without overshoot; `HPP/TLM` `90°` scattering is energy-conserving and involutive (`U^2 = I`); and the 2-tap cyclic `GF(2)` involution `i ^ ((i >> 3) & 7) ^ ((i >> 6) & 7)` lifts **all six dyadic strides `{1, 2, 4, 8, 16, 32}`** to `8/8` conflict-free SMEM banks.
9. **Non-Local Looped Spinor Dynamics, Monotonic Möbius–`LLB` Gyro-Anchor, `ε-Loxo-Rel` `2:1` GQA & `MP-2S(p=1/2)` (`SpinorLoopedLoxoRelAndLLB.lean`):** Identified radial turnover in uncapped `u / (1 + ||u||^2)` above `||u|| = 1`, replacing it with monotonic Poincaré–Möbius saturation (`ṽ_max = 0.40`, `49/9` margin), skew-symmetric even-`D` gyroscopic precession, Poincaré `LLB` relaxation, shifted `32`-plane `ε-Loxo-Rel` relative phase, Chiral-Pair `(k, Jk)` `2:1` GQA, pure bilinear local fields, Huginn detached pre-loop burn-in, `MP-2S(p = 1/2)` (`c_rms = 0.45`, `W_Q`-only Soft-Stiefel), and the exact factor-4 AM–GM positivity bound for the `609`-float/head causal Ewald far-field accumulator.
10. **Singular `1/psi*` Phase-Loop Divergence, Clone-Voting Probability Inflation & Unbalanced Shtuka Event Legs (`ShtukaJetAndPhaseLoopCollapse.lean`):** Eliminated singular `1/psi*` alignment terms via quadratic completion of squares (`2*beta*I* = alpha*J`), replaced naive clone-sum voting (where `k` redundant clones of a weaker branch flip the winner) with connected-component branchial overlap clustering, balanced Wake-birth (`+1`) vs. NREM-consolidation (`-1`) Shtuka filtration legs, and verified zero-SFU bipolar Genesis lead–lag pivot reciprocity (`T_eta * T_{1/eta} = 1`), 4-corner Walsh–Hadamard hub involution (`H_4^2 = 4 I_4`), nonsingular `SU(2)` phase-loop collapse gating (`V_loop(+I_2)=0` vs. `V_loop(-I_2)=4`), and inductive `SU(2)` RPN LIFO depth-`0` closure.
11. **Rank-1 Holonomy Erasure, Hyperloop State-Pooling Cancellation & Inverse-Zeta Precision Traps (`OctonionicAgencyAndCommunicatingCells.lean`):** Verified marginal-preserving `Y`-steering (`|delta| <= min(p, 1-p)`, peak at `Phi=0.5`), Degen/Artin 2-body associativity vs. 3-body associator cut (`||[a,b,c]|| = 2|sin theta|||c_perp||`), qutrit rank-2 coherent negation vs. rank-1 erasure, `3->7` Fano frame lock (`480×` reduction), `64`-cell shared-operator `NNT` communicating grid (`> 21×` smaller, preserving antisymmetric registers vs. pooled zeroing), zero-SFU Astra future-debt potential `V(q_eff, m)`, OKHAM `d=2` angular-momentum scale lock & Euler–binomial tail filter, and affine shift-stretch plasticity + 2-float `(tr, det)` 6-regime switching.
12. **3D-to-2D Ising Sheet Decoupling, Bernstein Averaging Blindness, `J'-Space` Carrier Drift & Co-Moving `NOW` Stability (`IsingLayerJSpaceAndWitnessShells.lean`):** Verified anisotropic `k_z = 0` sheet decoupling & `(Z/2Z)^3` Kummer parity projector, `[1,1,1]` 3-parent causal sheet zero-race stencil, signed balanced Kronecker single-word negative-limb packing, Lee–Yang `S^1` zero-mode extraction vs. Bernstein mean blindness, additive log-coupling rollout-and-rewind + `d >= 7` minimax cut + monotone ZPD DAG termination, `2(2l+1) = 2,6,10,14 -> 32` warp multipole shells & Unsöld zero drift torque, isotropic `13`-node cuboctahedral `D_3` kissing shell (`sum v v^T = 8 I_3`), Dehaene `J'-space` shift-invariant centered cone triad + associative Lagrange–Steiner Witness lever, and co-moving `NOW` skew-Padé delay passivity + Chartres 12-node unicursal cycle + reward-orthogonal Witness norm lock.
13. **Strict-`FP32` Coupled Inverse-Sqrt Instability, `Ad` $\mathbb{Z}_2$ Erasure & Curl-Free Collapse (`PostFP32TilesMooseLiftsAndWholeBrain2PC.lean`):** Verified `4,096 B` active (`k_active = 512` inside `GA102` L2) / `1,536 B` lossless quiescent (`512 + 1365 * 1536 = 2 MiB` exact) fitting `17.08B` live on existing 2 PCs and `86.06B` whole brain on upgraded 2 PCs (`4 × RTX 3090` + `216 GiB` RAM); self-correcting `BF16` residual inverse-sqrt cubic identity `(1-g)^3(64-33g+9g^2)` & Philox SR; `Sym^3` $\mathbb{Z}_2$-faithful spin-$3/2$ lift vs. `Ad` erasure; `2O` zero-multiply monomial & `2I` Galois cancellation; `hep-th/0104005` figure-8 `SU(2)` moose invariance; `log_2(3)` irrationality & Pythagorean comma; Raychaudhuri vorticity anti-collapse & `Oct8` `Spin(8)` triality; and prior-likelihood identifiability + Marr–Albus 4-claw sparsity.

---

## Machine-Checked Lean `v4.14.0` Proof Suite (`23` Modules, `149` Theorems, Zero `Mathlib`)

| Module | Thms | Certified Invariants |
| :--- | :---: | :--- |
| [`SU2CayleyNorm.lean`](lean/QCPFInvariants/SU2CayleyNorm.lean) | `4` | Euler 4-square norm law, zero-SFU Cayley rotor & right `U(1)` Hopf fiber invariance |
| [`JointNullspace.lean`](lean/QCPFInvariants/JointNullspace.lean) | `5` | `AlphaEdit` rank-1 nullspace zero-interference & Dual `GradMax` Step-0 zero-shock |
| [`RNSClockPeriod.lean`](lean/QCPFInvariants/RNSClockPeriod.lean) | `6` | Odd-prime clock (`111,546,435`), CRT uniqueness, `6-of-8` erasure recovery (`< 255,255`) & `7-of-8` single-prime error correction |
| [`GudermannianBridge.lean`](lean/QCPFInvariants/GudermannianBridge.lean) | `2` | Zero-SFU Gudermannian–Cayley `H^3 -> SU(2)` norm law & positive tree-depth clamp |
| [`CnoidalQuadrature.lean`](lean/QCPFInvariants/CnoidalQuadrature.lean) | `8` | Stereographic & particle–wave quadrature circle, `(3,4,5)/64` rail, radial interval trapping |
| [`DarkSectorAndHolonomy.lean`](lean/QCPFInvariants/DarkSectorAndHolonomy.lean) | `6` | Hopf `S^2` dark-sector erasure, non-Abelian Cayley holonomy, Jia `|θ| ≤ π/2 < π` cone |
| [`CompetingHazardAndQQ.lean`](lean/QCPFInvariants/CompetingHazardAndQQ.lean) | `5` | 3-channel GKSL simplex, schedule-invariant Born odds, cubic survival, sub-unit Lüders `QQ == 0` |
| [`BilateralSheafAndBAC.lean`](lean/QCPFInvariants/BilateralSheafAndBAC.lean) | `7` | Two-sided `SU(2)` callosal sheaf, `Z_2`-invariant boundary overlap, `4g_2 = g_1^2`, Meissner `4×`, L5 BAC zero-hallucination, `GABA_B` shunt |
| [`FLINTAndIkedaStencils.lean`](lean/QCPFInvariants/FLINTAndIkedaStencils.lean) | `3` | `FLINT` event Householder norm preservation/involution & Ikeda odd-stencil drift cancellation |
| [`SpacetimeAndCausalDiamond.lean`](lean/QCPFInvariants/SpacetimeAndCausalDiamond.lean) | `6` | Pure-integer 16-blade `Cl(1,3)` (`I^2 = -1`, zero `sqrt(-1)`), `Cl+(1,3)` rotor norm, conformal null-cone blindness vs. `Omega^4 V` volume lock & obstacle pinch |
| [`ModularLanglandsAndContextuality.lean`](lean/QCPFInvariants/ModularLanglandsAndContextuality.lean) | `8` | `WeilMeasure` sub-unit kernel & `Z_2` character, `y^2 = x^3 - x` modularity across `{3..23}`, ATG `3×4` `[6,7]` & `CAT(0)` 4-cycle sheaf, Anselmi bifurcation, Sure-Thing & Cayley `K_LG = 6337/4225 > 1` |
| [`GenesisPrimeTensionAndCayleyPassivity.lean`](lean/QCPFInvariants/GenesisPrimeTensionAndCayleyPassivity.lean) | `7` | Method 2 prime zero-tension sieve, Möbius/Kalmár dual resolvents, zero-wall anti-buckling, LPS 4-square prime rotors, Cayley–Schur passivity defect & Warburg `-45°` bisector |
| [`ChiralDMAndVariationalPhi4.lean`](lean/QCPFInvariants/ChiralDMAndVariationalPhi4.lean) | `7` | Chiral DM/LLG Lyapunov law, joint `Phi_4` symmetry, zero-SFU rational anti-overshoot, coupled `ExactXAXB`, MP row-perm alignment & orthogonal Born pool |
| [`HarmonicChordAndNestedCavity.lean`](lean/QCPFInvariants/HarmonicChordAndNestedCavity.lean) | `9` | `1:2:3:4` Chebyshev chord harmonics, Helmholtz partition, nested-shell Rabi vs. `50%` diffusion, antipodal `N/4` interference, DMN cavity, enstrophy, 4-bucket, world-echo & `[0.04, 0.96]` `AHP` recirculation |
| [`VernierPLLAndTelescopingNucleus.lean`](lean/QCPFInvariants/VernierPLLAndTelescopingNucleus.lean) | `5` | Survival-threshold echo extinction, jitter-honest comb release, zero-SFU PLL tempo contraction, mod-12 primes & telescoping `SU(2)` nucleus reversible unbinding |
| [`BilateralZeroDivisorAndCliffordErgodicity.lean`](lean/QCPFInvariants/BilateralZeroDivisorAndCliffordErgodicity.lean) | `9` | Hurwitz `8D` zero-blindspot ceiling, `16D` zero-divisor blindness, `2`-view exact fold recovery, cross-hemisphere syndrome & epistemic question, `+v / -v` unconfounding, Clifford-torus `16`-orthant ergodicity, async Callosum `SeqLock`, zero-SFU FMA unit polisher & `HPP/TLM` `90°` unitary scattering |
| [`VortexDipoleSwizzleAndDualPrimeGraph.lean`](lean/QCPFInvariants/VortexDipoleSwizzleAndDualPrimeGraph.lean) | `6` | Stokes 2D-to-3D vortex-dipole roll-up & aspect drag, 2-tap cyclic `GF(2)` XOR SMEM swizzle (`8/8` conflict-free across `{1,2,4,8,16,32}`), Spivak remap widening & monoid merge, masked modular `1 -> 1/2` energy drop, `3`-side `2/3` stencil & dual Near/Far prime-graph bias detector |
| [`SpinorLoopedLoxoRelAndLLB.lean`](lean/QCPFInvariants/SpinorLoopedLoxoRelAndLLB.lean) | `7` | Monotonic Poincaré–Möbius `ṽ_max = 0.40` (`49/9` margin), even-`D` gyroscopic precession, Poincaré `LLB` gyro-anchor, `ε-Loxo-Rel` relative phase & `(k, Jk)` `2:1` GQA, pure bilinear local fields, `MP-2S(p=1/2)` polar preconditioner & causal Ewald factor-4 AM–GM positivity |
| [`ShtukaJetAndPhaseLoopCollapse.lean`](lean/QCPFInvariants/ShtukaJetAndPhaseLoopCollapse.lean) | `6` | Genesis bipolar lead–lag pivot reciprocity, `ShtukaCondition` jet-filtration barcodes & leg cancellation, 4-corner Walsh–Hadamard hub involution & multi-prime sum subadditivity, nonsingular `SU(2)` phase-loop collapse gate & focus alignment, clone-invariant branchial clustering & `SU(2)` RPN LIFO depth-`0` closure |
| [`OctonionicAgencyAndCommunicatingCells.lean`](lean/QCPFInvariants/OctonionicAgencyAndCommunicatingCells.lean) | `8` | `Phi=0.5` marginal-preserving steering, Degen/Artin vs. 3-body associator cut, qutrit rank-2 coherent negation, `3->7` Fano frame lock & 7D Lagrange–Killing metric, `64`-cell shared-operator `NNT` communicating grid, zero-SFU Astra future-debt potential, OKHAM `d=2` scale lock & binomial tails, affine shift-stretch commutator & `(tr, det)` 6-regime switch |
| [`IsingLayerJSpaceAndWitnessShells.lean`](lean/QCPFInvariants/IsingLayerJSpaceAndWitnessShells.lean) | `9` | Anisotropic `3D->2D` Ising decoupling & Kummer parity, `[1,1,1]` causal sheet stencil, balanced Kronecker packing, Lee–Yang zero-mode vs. Bernstein blindness, log-rollout / `d >= 7` / ZPD DAG termination, `2(2l+1) -> 2L^2` warp shells & Unsöld zero torque, `13`-node cuboctahedral `D_3` balance, Dehaene `J'-space` triad & Witness lever, co-moving `NOW` skew-Padé passivity, 12-shell unicursal cycle & Witness norm lock |
| [`PostFP32TilesMooseLiftsAndWholeBrain2PC.lean`](lean/QCPFInvariants/PostFP32TilesMooseLiftsAndWholeBrain2PC.lean) | `8` | Post-`FP32` `4,096 B` / `1,536 B` tiles (`2 MiB` exact) & 2-PC `17.08B`/`86.06B` fit, `BF16` self-correcting residual inverse-sqrt & Philox SR, `Sym^3` $\mathbb{Z}_2$-faithful lift vs. `Ad`, `2O` monomial & `2I` Galois cancel, `hep-th/0104005` figure-8 `SU(2)` moose, `log_2(3)` irrationality & Pythagorean comma, Raychaudhuri vorticity & `Spin(8)` triality, prior-ratio identifiability & Marr–Albus 4-claw sparsity |
| [`OzakiGramFreeGenomicTernaryAndGodement.lean`](lean/QCPFInvariants/OzakiGramFreeGenomicTernaryAndGodement.lean) | `8` | Genomic-Ternary `768 B/Mote` (`3.0 B/n`, `2 MiB` exact) + `6-bit` cerebellar (`88.25 GiB` current-2-PC `86.11B` fit), base-3 `10-bit` bijection, symmetric 2-GEMM `BF16` Ozaki Gram split, Gram-free pre-whitened Lie-group `MP-2S`, `4D` `SU(2)` Godement Interchange vs. `8D` octonion tear, zero-bias `[Maybe Spinor]` `8×` compaction, Naturality-Prism 1-shot completion & split surprise, odd-antisymmetric ternary snap |

---

## Practical Consequences (Subject to De-Quantized Falsification)

If the empirical gates in [`Holofield`](https://github.com/Vibin6up/Holofield/blob/main/QUANTUM_HOLOFIELD_MASTER_BUILD.md) pass against matched-byte Abelian (`[U_i, U_j] = 0`), pure Markov ($\omega = 1$), and `SO(3)` quotient controls:
1. **Multi-modal possibility superposition on classical GPUs:** Decoupling occupancy $\Phi_i$ from orientation/phase $q_i$ holds bimodal or occluded hypotheses without averaging them onto false midpoints.
2. **$O(1)$-register temporal resonance & calibrated abstention:** Bounded-memory loops handle non-context-free quasi-periodic patterns and emit calibrated `P_abstain^(T)` epistemic queries instead of forced hallucinations.
3. **Distractor-immune working memory without blocking faint cues:** Phase-unlocked states ($d \to 0^+$) admit weak signals; phase-locked states ($d > 0$) screen uncorrelated distractors and block top-down hallucination when bottom-up input is zero.
4. **Simultaneous vigilance & execution + intrinsic event time:** Bilateral `H_R`/`H_L` hemispheres separate broad anomaly monitoring from focal commitment, while causal-diamond volume $V_\diamond$ prevents idle blank-wall ticks from washing out episodic traces.

---

## Reproduce Verification Offline (`< 5 Seconds`)

Requires Lean `v4.14.0` (via `elan`) for `lake build`, and Python `3.11+` + PyTorch (CPU or CUDA) for the numerical stress suite:

```bash
# 1. Build all 23 zero-Mathlib Lean modules & audit SPEC_LOCK.json (SHA-256, 149 theorems, 0 sorry)
python3 verify_qcpf.py

# 2. Run all 19 standalone tests (including Module 23 Ozaki / Gram-free / Genomic-Ternary 86B / Godement / Naturality-Prism)
PYTHONPATH=. python3 -m unittest discover -s tests -v
```

---

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`docs/QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md`](docs/QUANTUM_CLASSICAL_POSSIBILITY_FIELD_PAPER.md) | Full 9-section unifying mathematical paper, formal proof ledger, and 150+ entry bibliography. |
| [`docs/HOLOFIELD_V4_CHIRAL_SOLITON_ADDENDUM.md`](docs/HOLOFIELD_V4_CHIRAL_SOLITON_ADDENDUM.md) | Clean-room `Sprints Q7–Q16` (`Holofield v4.0–v4.9`) & `Sprints M5/T1/T2/T3` (`Mote v0.5–v0.9.5`) handoff addendum: Modules 13–23 including Genomic-Ternary `768 B` / `0.75 B/cell` whole-brain fit, Gram-free + Ozaki `MP-2S`, and Godement / Naturality-Prism. |
| [`lean/QCPFInvariants/`](lean/QCPFInvariants/README.md) | Self-contained zero-Mathlib Lean `v4.14.0` proofs (`23` modules, `149` theorems) and `SPEC_LOCK.json`. |
| [`verify_qcpf.py`](verify_qcpf.py) | Standalone `SPEC_LOCK.json` / `lake build` verifier and pure-PyTorch `SU(2)` reference helpers. |
| [`tests/test_qcpf_invariants.py`](tests/test_qcpf_invariants.py) | `19`-test suite covering Lean lock, 4-mode anti-vacuity, RTX 3090/CPU stress, Modules 1–23, Ozaki/Gram-free/Genomic-Ternary `86.11B`, Godement/Naturality-Prism & link hygiene. |
| [`CITATION.cff`](CITATION.cff) · [`NOTICE`](NOTICE) · [`LICENSE`](LICENSE) | Machine-readable citation metadata, clean-room attributions, and Apache-2.0 license. |

---

## Citation

```bibtex
@techreport{rainwater2026qcpf,
  author      = {Rainwater, Michael},
  title       = {Biphasic Spinor--Soliton Possibility Fields: Unifying Classical Soliton Mechanics, Modular Cnoidal Gauge Forks, Open-Quantum Lindblad Collapse, and Bilateral Ephaptic Neurodynamics in Bounded-Memory Neural Networks},
  institution = {6upLabs / Vibin6up},
  number      = {QCPF-v1.5.0},
  year        = {2026},
  month       = dec,
  note        = {GitHub Release v1.5.0; 23 zero-Mathlib Lean 4.14.0 modules (149 theorems) and 19 verification suites},
  url         = {https://github.com/Vibin6up/QCPF/releases/tag/v1.5.0}
}
```

## License

Licensed under the **Apache License, Version 2.0** (`Copyright 2026 Michael Rainwater`). See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE) for full terms and attribution.
