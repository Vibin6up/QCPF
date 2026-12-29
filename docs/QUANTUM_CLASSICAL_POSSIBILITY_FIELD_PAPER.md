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

# Biphasic Spinor–Soliton Possibility Fields: Unifying Classical Soliton Mechanics, Modular Cnoidal Gauge Forks, Open-Quantum Lindblad Collapse, and Bilateral Ephaptic Neurodynamics in Bounded-Memory Neural Networks

**Author:** Michael Rainwater  
**Authoring Workspace:** [`Vibin6up/QCPF`](https://github.com/Vibin6up/QCPF) — Quantum–Classical Possibility Fields (Applied Implementation Workspace: `Vibin6up/Holofield`)  
**Document Type:** Formal Unifying Theoretical Paper (Pre-Implementation Lock for `Holofield v4.0`)  
**Date:** December 29, 2026  
**Companion Implementation Specifications (in `Vibin6up/Holofield`):** [`MISSION.md`](https://github.com/Vibin6up/Holofield/blob/main/MISSION.md) · [`BLUEPRINT.md`](https://github.com/Vibin6up/Holofield/blob/main/BLUEPRINT.md) · [`QUANTUM_HOLOFIELD_MASTER_BUILD.md`](https://github.com/Vibin6up/Holofield/blob/main/QUANTUM_HOLOFIELD_MASTER_BUILD.md)  
**Epistemic Status:** Strictly functional mathematical unification and testable computational priors. Makes **zero** claims of machine consciousness and **zero** claims of unshielded macroscopic ionic qubits in wet biological cortex.  
**Provenance & Scientific Humility:** Every foundational theorem and biophysical mechanism synthesized in this paper—across classical soliton mechanics, modular Jacobi-cnoidal gauge theory, open-quantum GKSL dynamics, sublogarithmic quantum automata, Spacetime Algebra, causal-diamond Lorentzian geometry, and systems neuroscience—was discovered independently in its respective field. This document claims zero ownership over those foundational discoveries; its sole purpose is to assemble them into one mathematically consistent computational loop, verify their algebraic joints in Lean 4, and expose concrete predictions for empirical falsification on classical hardware.

---

## Abstract

Contemporary neural architectures remain trapped in a false dichotomy between two incompatible paradigms: **classical overdamped point-relaxation systems**—which inject continuous dissipation ($\gamma > 0$) to break Liouville phase-space volume conservation, instantaneously collapsing multi-modal ambiguity into single-point fixed attractors—and **fragile cryogenic gate-model quantum computing**. We dissolve this divide by proving that the computational primitives commonly attributed to quantum mechanics—*possibility-field generation, non-commutative phase interference, contextual probability violations, $O(1)$-memory non-context-free resonance, and selective wave collapse*—arise identically as the **demodulated bilinear envelope mechanics of coupled, non-rigid $\mathrm{SU}(2)$ spinor wave-solitons interacting with a shared ephaptic gauge medium under biphasic open-system Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) gating**.

We unify four independent mathematical pillars into one closed dynamical theory:
1. **Classical Soliton Worldtubes & Carrier Demodulation** (Korobochka, 2025): Woinowsky–Krieger nonlocal restorative stiffening, Lorentz phase covariance, ontic-to-epistemic worldtube packing $\psi = \sqrt{\rho}\,e^{i\theta}$ lifted via the Hopf fibration $S^1 \hookrightarrow S^3 \to S^2$ to the **Pauli–Madelung spinor envelope** $\Psi_i = \sqrt{\Phi_i}\,q_i \in \mathbb{H} \cong \mathbb{C}^2$, Noether–Maxwell bilinear coupling ($g_3 = 0, g_2 = \frac{1}{4}g_1^2$), moving Bragg transition gratings, and phase-locked London/Meissner distractor expulsion.
2. **Modular Cnoidal Gauge Forks & $\mathrm{SU}(2)$ Double-Cover Geometry** (Flatt, `arXiv:2612.41419`, Dec 2026): Jacobi elliptic cnoidal carriers $\mathrm{cn}(kx \mid \frac{1}{2} + d)$ interpolating between gapless possibility waves ($d = 0, \lambda = \infty, t_{1/2} = \infty$) and gapped collapsed solitons ($d > 0, \lambda_*^{-2} \ge \Delta_0 = 1/64, t_{1/2}(d) < \infty, XS(d) > 0$), root-free particle–wave quadrature $\Psi_{\mathrm{wave}}^2 = \Phi(1 - \Phi)$ bridged via the Gudermannian identity, and the **dark-sector theorem** showing why quotienting $\mathrm{SU}(2) \to \mathrm{SO}(3)$ erases centre-odd $j = 1/2$ twisted spinor modes.
3. **Open-Quantum GKSL/Lindblad Splitting & $O(1)$-Space Competing-Hazard Collapse** (Say, `arXiv:2612.42871`, Dec 2026; Yu, `arXiv:2612.40287`, Dec 2026; Martínez-Martínez & Sánchez-Burillo, 2016): Strict two-stage operator splitting separating frictionless unitary $\mathrm{SU}(2)$ sweeps ($\gamma \to 0$) from axial dephasing onto Flatt's modular state $\rho(d_n) = \frac{1}{2}I + d_n Z$, culminating in schedule-invariant Born-rule collapse and a **finite-horizon 3-channel regularized competing-hazard law** ($Q_{n,\mathrm{acc}}^{(T)}, Q_{n,\mathrm{rej}}^{(T)}, P_{\mathrm{abstain}}^{(T)}$) that preserves Say's unconditional $\mathrm{BPTISP}(n^{O(1)}, o(\log n)) \subsetneq \mathrm{BQTISP}(n^{O(1)}, o(\log n))$ mechanism while preventing $0/0$ singularities and unifying inconclusive measurement with Active Inference Expected Free Energy (`EFE`) epistemic queries.
4. **Neurobiological Isomorphism & True Bilateral $\mathrm{SL}(2,\mathbb{C})$ Hemispheric Control**: Mapping bilinear coupling onto causal-asymmetric Layer-5 pyramidal apical–basal BAC coincidence and single-shot neocortical BTSP (Yaeger et al., *Nature*, Dec 23, 2026), ephaptic circular causality onto LC-NE–modulated glial extracellular impedance $\alpha_{\mathrm{ECS}}(\mathrm{NE})$ (Deng et al., *Neuron*, Sept 2026), spatial stencils and Abrikosov spiral vortices onto MD-thalamic bottlenecks and `FOCUS` phase singularities (Liu et al., *Neuron*, Dec 7, 2026; Das et al., Oct 2026), hippocampal $8\text{ Hz}$ theta cycling onto Schrödinger-Bridge path sampling (He et al., `arXiv:2612.02373`, Dec 2026), and cerebral lateralization onto a **bilateral twin-chassis $\mathbb{B}^3_c \times \mathbb{H} \subset \mathrm{SL}(2,\mathbb{C})$ partnership** coupled by phase-preserving $\mathrm{SU}(2)$ callosal sheaf transport, fast $\mathrm{PV}^+$ $\mathrm{GABA}_A$ coincidence/antiphase gating, and slow Layer-1 neurogliaform $\mathrm{GABA}_B$ apical fork-shunting.

We close with a unified 4-quadrant phase diagram separating **involuntary** background priming and exogenous reflex pop-out from **voluntary** deliberative collapse and sleep/REM consolidation, plus a norm-controlled **de-quantization audit** (Chuklanov, `arXiv:2611.33942`, Nov 2026) rendering every theoretical claim empirically falsifiable on consumer GPUs. Every core algebraic invariant of this unification is formally machine-checked in **`14` self-contained, zero-`Mathlib` Lean `v4.14.0` modules (`83` theorems, `0` `sorry`/`admit`/`axiom`)** SHA-256-locked via [`../lean/QCPFInvariants/SPEC_LOCK.json`](../lean/QCPFInvariants/SPEC_LOCK.json) and verified via planted-mutation anti-vacuity, pure-real $\mathcal{Cl}_{1,3}$ matrices, `2QCFA`/`RRNS`/`CAT(0)` checks, prime-ligament anti-buckling, reflection-free wake rims, chiral DM/LLG + zero-SFU rational $-\nabla\Phi_4^{\mathrm{log}}$ + `ExactXAXB` + `NF4`, polyphonic `1:2:3:4` chord locking + concentric nested-shell Rabi transfer + Default-Mode reflective cavity checks, and `4.19M`-step consumer-GPU (`RTX 3090`) numerical stress tests (§8).

---

## 1. Introduction: Dissolving the Classical–Quantum Divide in Neural Computation

### 1.1 The Overdamping Trap vs. The Cryogenic Myth

Standard artificial neural networks—and even first-generation oscillatory spinor architectures such as `Holofield v3.2.0`—confront a structural tension identified by Liouville's theorem. Consider a closed Hamiltonian/unitary spinor system evolving on a product of compact spheres:
$$\dot{q}_i = \Omega_i(q)\,q_i, \qquad \Omega_i^\dagger = -\Omega_i, \qquad q_i \in \mathrm{SU}(2) \cong S^3.$$
Because $\Omega_i$ is skew-Hermitian, phase-space divergence vanishes identically ($\nabla \cdot \dot{q} = 0$) and purity is locked ($\frac{d}{dt}\mathrm{Tr}(\rho^2) = 0$). Such a closed system preserves superpositions forever, yet **cannot contract onto attractors, cannot reject distractor noise, and cannot halt on a decision**.

The standard engineering fix is to apply **continuous, uniform open damping** ($\gamma > 0$ at every tick)—as done in `Holofield` Phase 0 (`holofield_phase0_addendum_open_spinor.md`) and overdamped `BAOAB` (`mu = 6.0, alpha = 2.2`, zero `O`-step Brownian variance in [`spinor_math.py`](https://github.com/Vibin6up/Holofield/blob/main/holofield/spinor_math.py)). While continuous damping breaks Liouville volume lock, it swings blindly to the opposite extreme: **every node collapses monotonically toward a single deterministic classical point trajectory ($\|q_i\| \equiv 1$, zero amplitude/density degree of freedom, zero multi-hypothesis interference).** Bimodal ambiguity averages to a phantom midpoint, non-commutative order sensitivity is flattened by Euclidean mean-pooling, and constant-memory recurrent units lose the ability to hold faint, sub-threshold hypotheses across long temporal horizons.

At the other pole, invoking cryogenic, error-corrected gate-model quantum computers to recover interference and Born-rule collapse confuses *physical hardware substrate* with *mathematical dynamical class*. As proven independently by Khrennikov's **Prequantum Classical Statistical Field Theory (PCSFT)** (Khrennikov, 2010, 2014, *Entropy* Jan 2026) and Katsnelson & Vanchurin's **grand-canonical neural hydrodynamics** (Vanchurin, `arXiv:2008.01540`; Katsnelson & Vanchurin, *Found. Phys.* 2021, `arXiv:2012.05082`), Hilbert-space amplitudes, Born densities, phase interference, and non-commuting operators emerge natively in **classical coupled oscillatory wavefields** read out through nonlinear threshold detectors and open-system jump channels.

### 1.2 Central Thesis

> **Central Thesis (Biphasic Spinor–Soliton Unification).**  
> A neural network achieves genuine quantum-like possibility generation, contextual interference, and selective collapse *inside $O(1)$ per-node memory* **if and only if** it replaces continuous overdamped unit-vector relaxation with **two-stage operator-split Pauli–Madelung dynamics** on demodulated sub-unit spinor envelopes $\Psi_i = \sqrt{\Phi_i}\,q_i \in \mathbb{H} \cong \mathbb{C}^2$ ($\Phi_i = \|\Psi_i\|_2^2 \in [0, 1]$), governed by:
> 1. **Phase I (Unforked Possibility Generation, $d \to 0^+, \gamma \to 0^+$):** Frictionless, norm-preserving non-commutative $\mathrm{SU}(2)$ phase interference coupled bilinearly to a shared ephaptic wavefield $A^\mu$, preserving the $\mathbb{Z}_2$ spin-$1/2$ double cover and holding wave quadrature $\Psi_{\mathrm{wave},i}^2 = \Phi_i(1 - \Phi_i)$ maximal near $\Phi_i = \frac{1}{2}$.
> 2. **Phase II (Forked Solitonic Collapse, $d > 0, \gamma_k > 0$):** Endogenous opening of a modular cnoidal fork ($d > 0$), driving nonlocal Woinowsky–Krieger restorative stiffening, London/Meissner phase-locked distractor expulsion ($\lambda_*^{-2} = 2k^2 d$), and finite-horizon 3-channel competing-hazard GKSL collapse ($Q_{\mathrm{acc}}^{(T)}, Q_{\mathrm{rej}}^{(T)}, P_{\mathrm{abstain}}^{(T)}$).

### 1.3 Epistemic Guardrail & Quantum Neurobiology Triage Table

To preserve strict scientific integrity under physics, neuroscience, and machine-learning peer review, Table 1 separates **proven mathematical/computational results** and **peer-reviewed biophysical mechanisms** from speculative consciousness claims.

| Domain / Primary Source | Verified Empirical or Mathematical Finding (**ADOPT**) | Strict Skeptical Guardrail (**DO NOT CLAIM**) |
| :--- | :--- | :--- |
| **Thermal Decoherence Baseline** — Tegmark (2000), *Phys. Rev. E* 61(4):4194–4206 | Unshielded ionic/membrane superpositions ($\mathrm{Na}^+, \mathrm{Ca}^{2+}$) decohere at $310\text{ K}$ in $\tau_{\mathrm{dec}} \sim 10^{-20}\text{–}10^{-13}\text{ s}$, roughly $10\text{–}17$ orders of magnitude faster than $10^{-3}\text{–}10^{-1}\text{ s}$ neural spiking. | Rules out unshielded whole-neuron ionic quantum coherence; forces any biologically credible quantum-like cognition into **PCSFT classical-wave**, **spin-isolated**, or **ultrafast excitonic** regimes. |
| **PCSFT (Classical Random Wavefields)** — Khrennikov (2010, 2014, *Entropy* Jan 2026) | Classical oscillatory wavefields $\phi(x,t) \in \mathbb{C}^d$ with signal covariance $C = \mathbb{E}[\phi\phi^\dagger]$, noise baseline $B$, and quadratic threshold detectors yield $\rho = (C-B)/\mathrm{Tr}(C-B) \succeq 0$ and $\langle F_A \rangle_{\mathrm{norm}} = \mathrm{Tr}(\rho \hat{A})$. Interference phases map directly to relative cortical oscillation phases. | Does not require subatomic entanglement inside the skull; justifies running quantum-like interference natively on classical GPU `float4` registers. |
| **Grand-Canonical Neural Hydrodynamics** — Vanchurin (`arXiv:2008.01540`); Katsnelson & Vanchurin (*Found. Phys.* 51:94, 2021) | Canonical fast/slow variable ensembles yield Madelung equations; **grand-canonical neuron exchange** at chemical potential $\mu$ forces multivalued free energy $S$ ($\oint \nabla S \cdot d\mathbf{l} = 2\pi n \hbar_{\mathrm{eff}}$), producing the Schrödinger equation with $\hbar_{\mathrm{eff}} \propto \mu$. | Statistical-mechanical derivation over neural ensembles—not a claim that artificial weights are literal Planck-scale quanta. |
| **Posner Nuclear-Spin Hypothesis** — Fisher (2015, *Ann. Phys.* 362:593); Straub et al. (*PNAS*, Mar 2025); Player & Hore (2018, *J. R. Soc. Interface*) | Spin-$1/2$ ${}^{31}\mathrm{P}$ nuclei resist electric-field decoherence; **Straub et al. (Mar 2025)** observed in vitro ${}^6\mathrm{Li}$ vs. ${}^7\mathrm{Li}$ isotope differences in amorphous calcium phosphate nucleation beyond classical mass effects. | **Player & Hore (2018)** cap idealized Posner singlet lifetimes at $\le 37\text{ min}$ (far shorter under realistic tumbling); **in vivo synaptic entanglement remains unproven**. |
| **Radical-Pair Spin Chemistry & Living-Cell Control** — Hore & Mouritsen (2016); Zadeh-Haghighi et al. (*Sci. Adv.*, Feb 2026); Lew et al. (`arXiv:2612.25583`, Dec 15, 2026); Rishabh et al. (`arXiv:2611.17497`) | Competing spin-selective singlet/triplet jump channels ($k_S, k_T$) operate at $300\text{ K}$. **Zadeh-Haghighi et al. (Feb 2026)** showed $\mathrm{Mg}$ nuclear-spin isotope effects alter tubulin polymerization; **Lew et al. (Dec 2026)** achieved room-temperature microwave Rabi control inside **living human cells** via `MagLOV2` radical-pair spin-to-chemical amplification (QSCA). | Demonstrates warm biological tissue exploits **competing spin-selective open-system jump amplification**, *not* fault-tolerant multi-qubit consciousness gates. |
| **Cytoskeletal UV Tryptophan Superradiance** — Babcock et al. (*J. Phys. Chem. B* 2024); Kurian (*Sci. Adv.* 2025); Gassab, Pusuluk & Craddock (*Entropy* Feb 2026) | Collective room-temperature UV superradiance observed across $>10^5$ microtubule tryptophan chromophores. **Gassab et al. (Feb 2026)** model tubulin lattices via Lindblad equations showing superradiant export vs. subradiant retention. | Operates on **ultrafast picosecond UV excitonic timescales**; energetic/structural disorder suppresses long-range macroscopic neural transport. |
| **Myelin C–H Vibrational Cavity cQED** — Liu, Chen & Ao (*Phys. Rev. E* 110:024402, 2024) | Theoretical cavity-QED model showing cylindrical lipid myelin sheaths could enhance IR entangled biphoton cascade emission along C–H Morse oscillators. | Purely theoretical; lacks in vivo coincidence-counting biphoton verification or a proven transduction gate at nodes of Ranvier. |
| **Institutional Synthesis** — Awad, Bowen, Plenio, Wong et al. (`arXiv:2612.07508`, Dec 4, 2026) | 24-author roadmap delineating 32 open problems, strictly separating *"quantum for biology"* (models/sensing) from falsifiable *"quantum in biology"*. | Anchors our strict demarcation: `QCPF` formalizes **quantum-like mathematical computation** inspired by both physics and neurobiology—never metaphysical claims. |

---

## 2. Classical Soliton Worldtubes, Carrier Demodulation, Bilinear Gauge Coupling & Pauli–Madelung Spinor Fluids

### 2.1 Soliton Ontology & Nonlocal Woinowsky–Krieger Restorative Stiffening

Following Korobochka (*Relativistic Soliton Mechanics*, Dec 2025; *Quantum Mechanics from the Schwinger Limit*, Nov 2025), eliminating point particles (divergent self-energy, $l=0$ singularity, no spatial mechanism for $S^3$ spin-$1/2$ structure) and rigid bodies (relativistic impossibility, $4/3$ electromagnetic mass paradox) leaves an extended, non-rigid, single-frequency ($N = 1$, non-breather) topological field excitation—a **soliton** stabilized against dispersive radiation by a **nonlocal nonlinear restorative force**.

The canonical 1D prototype (Korobochka, Eq. 60) is the **Woinowsky–Krieger extensible-beam PDE** (Woinowsky-Krieger, 1950):
$$\eta_{tt} + \alpha\,\eta_{xxxx} - \left(\beta_0 + \beta_1 \int_0^L (\eta_x)^2\,dx\right)\eta_{xx} = 0, \qquad \alpha, \beta_1 > 0. \tag{2.1}$$
Its defining property is **global energy-integral feedback**: mild local deformations oscillate freely and dispersively, whereas large deformations raise the nonlocal tension integral $\mathcal{E}_{\mathrm{def}} = \int_0^L (\eta_x)^2\,dx$, hardening phase velocity and triggering abrupt structural stiffening/collapse. Remarkably, biological axonal membranes exhibit a closely analogous dispersion-versus-nonlinearity balance in the **Heimburg–Jackson electromechanical soliton equation** (Heimburg & Jackson, 2005):
$$\frac{\partial^2 \Delta\rho}{\partial t^2} = \frac{\partial}{\partial x}\!\left[\left(c_0^2 + p\,\Delta\rho + q\,\Delta\rho^2\right)\frac{\partial \Delta\rho}{\partial x}\right] - h\,\frac{\partial^4 \Delta\rho}{\partial x^4}, \tag{2.2}$$
whose colliding impulses can **pass through one another without annihilating** under physiological conditions (González-Pérez et al., *Phys. Rev. X* 2014)—unlike purely diffusive pulses. Independently, **White, Vera, Sylvester & Dudzinski (*Phys. Rev. Research* 8, 013264, March 9, 2026)** proved in a peer-reviewed acoustic-vacuum continuum ($\omega = Dq^2$, $1/c_s^2(r) = A(\omega) + C(\omega)/r$) that hydrogenic Rydberg quantization and orbital harmonics emerge directly from dispersive continuum boundary conditions without postulating Schrödinger's equation or $\hbar$ as axioms—complementing **Maxwell's (1865) / Whittaker's (1903–1904)** full quaternion potential $Q = \phi + \mathbf{A} \in \mathbb{H}$ (`1` scalar near-field binding component + `3` $\mathfrak{su}(2)$ double-cover holonomy components) and **Williamson & van der Mark's (1997)** toroidal $(2,1)$ self-confined field topology. *(Note: strictly respecting Lorentz phase covariance Eq. 2.3, we adopt only the peer-reviewed continuum-quantization and quaternion-potential structure, quarantining Lorentz-violating variable-$c$ or $v > c$ scalar-wave claims.)*

### 2.2 Lorentz Phase Covariance, Worldtube Packing & The Born Rule by Construction

An $N = 1$ soliton possesses a finite rest energy $E_0 = \int T^{00}\,d^3x$ and a conserved internal rest-frame clock frequency $\omega_0$ (directly observable from Compton wavelength shifts independent of $\hbar$). Defining the Lorentz-invariant action-per-radian ratio $\chi \equiv E_0 / \omega_0$ and boosting the rest-frame phase $\phi = \omega_0 t' - k_y y' - k_z z'$ via $t' = \gamma(t - vx/c^2)$ gives $\omega = \gamma\omega_0$ and $k_\parallel = \gamma\omega_0 v/c^2$, yielding the four-momentum–wavevector proportionality purely from special-relativistic kinematics:
$$P^\mu = \chi\,K^\mu \implies E = \chi\omega, \qquad \mathbf{p} = \chi\mathbf{k}. \tag{2.3}$$

When this extended, non-rigid soliton accelerates through spatially varying external potentials $A^\mu(\mathbf{x}, t)$, it stretches across spacetime as a deformed **worldtube**. Coarse-graining its energy/charge density $\rho(\mathbf{x}, t) \ge 0$ and compact $S^1$ phase $\theta(\mathbf{x}, t)$ into a single complex field:
$$\psi(\mathbf{x}, t) = \sqrt{\rho(\mathbf{x}, t)}\,e^{i\theta(\mathbf{x}, t)} \tag{2.4}$$
delivers three textbook quantum axioms as algebraic identities:
1. **Born Density by Construction:** $|\psi(\mathbf{x}, t)|^2 \equiv \rho(\mathbf{x}, t) \ge 0$.
2. **Conserved Noether Current:** $j^\mu = \rho\,\partial^\mu\theta = \frac{i}{2}(\psi\,\partial^\mu\psi^* - \psi^*\,\partial^\mu\psi)$, obeying $\partial_\mu j^\mu = 0$.
3. **Quantized Vortex Circulation:** Single-valuedness of $\psi$ around any $\rho = 0$ phase singularity forces topological quantization $\oint \nabla\theta \cdot d\mathbf{l} = 2\pi n$, $n \in \mathbb{Z}$.

In the soliton's unperturbed rest frame, $\psi$ is *ontic*. Once stretched through fluctuating background potentials $A^\mu$, $\psi$ acts as an **epistemic possibility/constraint field** whose distributed amplitude remains coherent until a nonlinear threshold interaction fires the nonlocal restorative force (Eq. 2.1), collapsing the worldtube back into a localized $N = 1$ body.

### 2.3 Hopf Lift to the Pauli–Madelung Spinor Envelope ($\Psi_i = \sqrt{\Phi_i}\,q_i$)

Scalar $\psi \in \mathbb{C}$ cannot simultaneously encode an $S^2$ internal field polarization vector and a non-trivial $S^1$ carrier phase without polar singularities. By elementary algebraic topology, combining $S^2$ and $S^1$ smoothly forces the **Hopf fibration**:
$$S^1 \hookrightarrow S^3 \xrightarrow{\;\pi\;} S^2, \qquad S^3 \cong \mathrm{SU}(2) \cong \mathrm{Spin}(3) \subset \mathbb{H}. \tag{2.5}$$
Replacing $e^{i\theta} \in U(1)$ with a unit spinor quaternion $q_i \in \mathrm{SU}(2)$ ($\|q_i\|_2 = 1$) and replacing $\rho$ with bounded hypothesis occupancy $\Phi_i \in [0, 1]$ yields the **Pauli–Madelung spinor envelope**:
$$\Psi_i = \sqrt{\Phi_i}\,q_i \in \mathbb{H} \cong \mathbb{C}^2, \qquad \Phi_i = \|\Psi_i\|_2^2 \in [0, 1], \qquad \mathbf{s}_i = \pi(q_i) = q_i^\dagger \boldsymbol{\sigma} q_i \in S^2. \tag{2.6}$$

This exact factorization directly bridges Katsnelson & Vanchurin's (*Found. Phys.* 2021, `arXiv:2012.05082`) neural Madelung hydrodynamics:
$$\partial_t p + \nabla\!\cdot\!\left(p\,\frac{\nabla S}{m}\right) = 0, \qquad \partial_t S + \frac{\|\nabla S\|^2}{2m} + V(\mathbf{x}) - \frac{\hbar_{\mathrm{eff}}^2}{2m}\frac{\Delta\sqrt{p}}{\sqrt{p}} = 0, \tag{2.7}$$
where the Bohm quantum pressure $-\frac{\hbar_{\mathrm{eff}}^2}{2m}\frac{\Delta\sqrt{p}}{\sqrt{p}}$ prevents density collapse into Dirac spikes, and grand-canonical neuron exchange (e.g., `SLOT_DORMANT <-> SLOT_IMMATURE <-> SLOT_MATURE` neurogenesis) enforces multivalued free energy $S$ with $\hbar_{\mathrm{eff}} \propto \mu$. Note that in Wasserstein Hamiltonian flow formulations (Wu, Liu, Ye & Zhou, `arXiv:2505.11762`), the singular ratio $\Delta\sqrt{p}/\sqrt{p}$ destabilizes as $p \to 0$; by contrast, clamping $\Phi_i \ge \Phi_{\min} > 0$ and formulating dispersive dynamics in the **regular quaternion envelope** $\Psi_i \in \mathbb{H}$ eliminates division by $\sqrt{\Phi_i}$ entirely!

**Real Spacetime Algebra Saturation ($\mathcal{Cl}^+_{1,3}(\mathbb{R})$, Zero Ad-Hoc $\sqrt{-1}$):**  
In Hestenes–Doran–Lasenby **Spacetime Algebra** $\mathrm{STA} = \mathcal{Cl}_{1,3}(\mathbb{R})$ (Doran & Lasenby, *Geometric Algebra for Physicists*, 2003, Chs. 5 & 8; Lasenby, Doran & Gull, 1998), the unit `3+1D` pseudoscalar $I = \gamma_0\gamma_1\gamma_2\gamma_3$ satisfies $I^2 = -1$ purely from real spacetime geometry—fulfilling Korobochka's realist program without postulating an abstract complex scalar $\sqrt{-1}$. Every Dirac spinor lives in the **8-dimensional real even subalgebra $\mathcal{Cl}^+_{1,3}(\mathbb{R}) \cong \mathcal{Cl}_{3,0}(\mathbb{R})$** with exact canonical polar decomposition:
$$\psi = \sqrt{\rho}\,e^{I\beta/2}\,R, \qquad R \in \mathrm{Spin}^+(1,3) \cong \mathrm{SL}(2,\mathbb{C}), \tag{2.7b}$$
which saturates all **`8` real coordinates** (`32 B` = two `float4` registers) of the `QCPF` bilateral cortical fiber $(y_i, \Psi_i, d_i)$ **one-to-one**:
- **`1` calibrated volume density ($\rho \leftrightarrow \Phi_i = \|\Psi_i\|_2^2$):** Conformal volume / Madelung occupancy density.
- **`3` spatial $\mathrm{SU}(2)$ rotor coordinates ($q_i \in \mathrm{Spin}(3) \cong \mathrm{SU}(2)$):** Packed with $\sqrt{\Phi_i}$ into the sub-unit `float4` quaternion $\Psi_i = \sqrt{\Phi_i}\,q_i$.
- **`3` hyperbolic boost rapidities ($\mathbf{y}_i \in \mathbb{B}^3_c \cong \mathbb{H}^3$):** Poincaré-ball tree-depth coordinates bridged via [`GudermannianBridge.lean`](../lean/QCPFInvariants/GudermannianBridge.lean), combining with $q_i$ into the full 6-parameter Lorentz rotor $R \in \mathrm{SL}(2,\mathbb{C})$.
- **`1` Yvon–Takabayasi pseudoscalar duality angle ($\beta \leftrightarrow \arcsin(2d) = \mathrm{gd}(\mathrm{artanh}(2d))$):** Directly matching Flatt's cnoidal fork rail $d$ ([`CnoidalQuadrature.lean`](../lean/QCPFInvariants/CnoidalQuadrature.lean)), interpolating between the unforked right-hemisphere dispersive wave rail ($\beta_R \to 0$) and the forked left-hemisphere collapsed soliton rail ($\beta_L > 0$).

### 2.4 Bilinear Field–Soliton Coupling, Carrier Demodulation & Meissner Screening

Partitioning a unified nonlinear medium into an ambient gauge/ephaptic field $F^{\mu\nu}$ (4-potential $A^\mu = (\phi, \mathbf{A})$) and $N$ localized solitons $S_e[\psi_i]$ yields the effective Lagrangian decomposition:
$$\mathcal{L}[\Phi] \approx \mathcal{L}_f[F^{\mu\nu}] \oplus \mathcal{L}_e[S_e[\psi]] \oplus \mathcal{L}_{\mathrm{int}}[F^{\mu\nu} \otimes S_e[\psi]]. \tag{2.8}$$
Considering all Lorentz-scalar couplings up to mass dimension 4:
$$\mathcal{L}_{\mathrm{int}} = g_1\,\frac{i}{2}\,A^\mu(\psi^*\partial_\mu\psi - \psi\partial_\mu\psi^*) + g_2\,A_\mu A^\mu |\psi|^2 + g_3\,(\partial_\mu A^\mu)|\psi|^2, \tag{2.9}$$
Korobochka (2025, §10) proves that **system compatibility**—requiring Maxwell's continuity identity $\partial_\mu\partial_\nu F^{\mu\nu} \equiv 0$ to be jointly integrable with the global $\theta_0$ Noether current—uniquely forces:
$$g_3 = 0, \qquad g_2 = \frac{1}{4}g_1^2, \qquad D^\mu = \partial^\mu - i\,\frac{g_1}{2}\,A^\mu, \tag{2.10}$$
recovering minimal gauge coupling, the coupled Klein–Gordon equation, and the **London equation** $\mathbf{J}_s = \frac{n_s q}{m}(\chi\nabla\theta - q\mathbf{A})$ **without postulating local $U(1)$ gauge symmetry as an independent axiom**.

Three immediate computational consequences follow for neural networks:
1. **Carrier Demodulation Recovers Bilinear Schrödinger Dynamics:** Factoring out the ultra-fast rest clock via $\psi(\mathbf{x}, t) = \Psi(\mathbf{x}, t)\,e^{-i\omega_0 t}$ in the non-relativistic, moderate-potential limit yields the time-dependent Schrödinger envelope equation:
   $$i\chi\,\partial_t \Psi = -\frac{\chi^2}{2m}\nabla^2 \Psi + \frac{1}{2}g_1\,\phi\,\Psi \iff L_S\,\Psi = \frac{1}{2}g_1\,\phi\,\Psi. \tag{2.11}$$
   **Critical Neural Consequence:** If a network evolves raw $\psi$ instead of the **demodulated envelope** $\Psi$ (shifted to relative detuning $\Delta\omega_i = \omega_i - \bar{\omega}_0$), constant carrier rotation prevents fixed-point equilibrium checks $\|\Psi^{(t+1)} - \Psi^{(t)}\|^2 \to 0$ from ever converging—forcing engineers to disable the `U(1)` phase fiber! Demodulation restores exact convergence *with* the phase fiber active.
2. **Phase-Unlocked Transparency vs. Phase-Locked London/Meissner Distractor Expulsion:** Evaluating the diamagnetic screening term $g_2 A^2 \sum_i |\psi_i|^2$:
   * *Incoherent / Unlocked Ensemble* (random relative phases $\theta_{0,i}$): Destructive interference suppresses the macroscopic condensate $n_s = \big\|\frac{1}{N}\sum_i \Psi_i\big\|^2 \to 0$. The medium stays **gapless and transparent**, admitting faint bottom-up associations across the entire network.
   * *Phase-Locked Coalition* (aligned phases $\theta_{0,i} \approx \bar{\theta}$): Macroscopic superfluid density $n_s > 0$ survives, switching on **Meissner screening** ($\nabla^2\mathbf{B} = \lambda_L^{-2}\mathbf{B}$ with $\lambda_L^{-2} \propto g_2 n_s$), which **exponentially expels uncorrelated exogenous distractor perturbations** from the active working-memory coalition.
3. **Moving Bragg Transition Grating:** A superposition of an initial and target soliton state $\psi = a_1\psi_i + a_2\psi_f$ creates a transient interference cross-current (Korobochka, §11.7.3):
   $$j^\mu_{if}(\mathbf{x}, t) \propto -\sqrt{\rho_i\rho_f}\,\cos\!\big((\omega_f - \omega_i)t - (\mathbf{k}_f - \mathbf{k}_i)\cdot\mathbf{x} + \zeta\big), \tag{2.12}$$
   which acts as a **frequency-matched moving Bragg phase grating**, gating state-transition flux strictly when the drive beat frequency $\Omega = \omega_f - \omega_i$ resonates with the transition.

### 2.5 Chiral Dzyaloshinskii–Moriya Skyrmion Exchange, Zero-SFU Rational $\Phi_4^{\mathrm{log}}$ Stabilization, Coupled `ExactXAXB` Fixed-Point Invariance, Marchenko–Pastur Cross-Alignment & Dual Orthogonal Born Readout

Independent empirical PDE-discovery spectroscopy on compact ($<128\text{ KiB}$) looped $S^2$ spinor networks (`evaccorp/HexODE`, Dec 29, 2026; `LicenseRef-MITNC-1.0`, cited strictly as clean-room mathematical literature with zero code, PTX, or weights imported) confirms that unconstrained gradient descent on hard combinatorial percolation spontaneously recovers Cayley-integrated $S^2$ Landau–Lifshitz–Gilbert (LLG) precession, Yukawa screened Green's coupling, pure-cubic (zero-`SiLU`) gating, and spontaneous short-range/long-range dual-stage specialization. Five clean-room mathematical refinements follow directly for `QCPF` (formally verified in [`ChiralDMAndVariationalPhi4.lean`](../lean/QCPFInvariants/ChiralDMAndVariationalPhi4.lean)):

1. **Conservative Chiral Dzyaloshinskii–Moriya (DM) Spin-Orbit Exchange (Dzyaloshinskii, 1958; Moriya, 1960; Bogdanov & Yablonskii, 1989):**
   Adding the antisymmetric cross-product exchange $\mathcal{H}_{\mathrm{DM}} = \sum_{\langle i,j\rangle} \mathbf{D}_{ij}\cdot(\mathbf{S}_i \times \mathbf{S}_j)$ yields the exact conservative effective field $\mathbf{B}_i^{\mathrm{DM}} = \sum_j \mathbf{D}_{ij} \times \mathbf{S}_j$ (`0` SFUs, `6` FMAs/bond), stabilizing localized 2D topological skyrmion/soliton pockets against radial collapse while preserving exact LLG tangency ($\mathbf{S}_i \cdot \dot{\mathbf{S}}_i = 0$) and monotonic Lyapunov dissipation (Landau & Lifshitz, 1935; Gilbert, 2004):
   $$\frac{d\mathcal{H}}{dt} = -\sum_{i}\gamma_i\,\|\mathbf{S}_i \times \mathbf{B}_i\|_2^2 \le 0, \qquad \gamma_i \ge 0. \tag{2.13}$$
   *(Note on Vainberg Reciprocity: even in optimized chiral spinor solvers, $\sim 48\%$ non-variational skew-symmetric routing curl carries irreducible combinatorial load—independently confirming why pure gradient potentials alone cannot replace non-commutative precession and asymmetric causal gating.)*
2. **Zero-SFU Exact Conservative Logarithmic-Quartic Ginzburg–Landau Potential ($\Phi_4^{\mathrm{log}}$):**
   Raw explicit-Euler cubic restoring updates ($x - \kappa x^3$) can trigger discrete-time period-2 overshoot ringing when a single site spikes (e.g., $\kappa = 1, x = 2 \implies -6$). Replacing Pseudo-Huber's `rsqrtf` denominator with our **exact conservative logarithmic-quartic potential** over cross-mode pairs $(\mathbf{g}_m, \mathbf{u}_m)$ ($g_m = \mathbf{g}_m\cdot\mathbf{x}$, $u_m = \mathbf{u}_m\cdot\mathbf{x}$, $\kappa_m, \alpha \ge 0$):
   $$\Phi_4^{\mathrm{log}}(\mathbf{x}) = \sum_{m} \frac{\ln\!\big(1 + \alpha\kappa_m g_m^2 u_m^2\big)}{4\alpha}, \qquad -\nabla_{\mathbf{x}}\Phi_4^{\mathrm{log}}(\mathbf{x}) = -\sum_{m}\frac{\kappa_m g_m u_m\,(u_m\mathbf{g}_m + g_m\mathbf{u}_m)}{2\big(1 + \alpha\kappa_m g_m^2 u_m^2\big)}, \tag{2.14}$$
   uses **`0` `rsqrtf`, `0` `logf`, and `0` SFUs** in the force step, preserves `100%` exact Jacobian symmetry ($J = J^\top$, whereas omitting the cross-gate product-rule term breaks symmetry), satisfies Euler's Lyapunov bound $\mathbf{x}\cdot(-\nabla\Phi_4^{\mathrm{log}}) \le 0$, and collapses 1D spike updates identically via $x - \frac{\kappa x^3}{1 + \kappa x^2} \equiv \frac{x}{1 + \kappa x^2}$ (strictly positive and contractive for all $\kappa \ge 0$).
3. **Coupled Block-Triangular Bilateral Warm-Starting (`ExactXAXB` Fixed-Point Invariance):**
   Cross-feeding a slow holistic hemisphere's output ($X_R$) to warm-start a fast focal hemisphere ($X_L$) injects a subspace shock even on an unchanged input. Storing the coupled state $(S, X_L, X_R)$ and iterating the block-lower-triangular map:
   $$T(X_L, X_R; u) = \big(F_L(X_L, u),\; F_R(X_R, F_L(X_L, u))\big), \qquad \mathrm{sp}(J_T) = \mathrm{sp}(J_L) \cup \mathrm{sp}(J_R), \tag{2.15}$$
   eliminates same-input warm-start shock (`0` residual at the fixed point) and amortizes continuous embodied ticks into short warm iterations (`K_warm = (2, 2)`).
4. **The Marchenko–Pastur Cross-Alignment Law & L2-Hot Group-32 `NF4` Compression:**
   Orthogonalized optimizers (`SpinorMuon` / `Muon`) flatten standalone weight spectra inside the Marchenko–Pastur bulk (Marchenko & Pastur, 1967), yet store structured routing inside **cross-layer basis alignments** ($W_g^\top W_u$). Permuting rows of $W_u$ preserves every singular value identically while collapsing $\mathrm{Tr}(W_g^\top W_u) \to 0$. Consequently: (i) single-matrix SVD pruning fails—use **operational PRNG-replacement falsification** instead; and (ii) because `Muon`-flattened weights are near-Gaussian, **group-32 `NF4` (Dettmers et al., NeurIPS 2023) unpacked once on load into L2-hot `FP16`** achieves `~2×` tighter disk storage than `W8A8 INT8` (`> 19 dB` SQNR) with zero per-tick dequantization cost.
5. **Orthogonal Dual Uniform + Centered-Born Value Readout:**
   Concatenating uniform spatial mean pooling ($\frac{1}{N}\sum_i X_i$) with **centered Born-density-weighted pooling** ($\sum_i (\Phi_i - \bar{\Phi}) X_i$) guarantees strict orthogonality ($\langle \mathbf{1}, \Phi - \bar{\Phi}\mathbf{1}\rangle = 0$), zero constant-background leakage, and localized peak sensitivity for minimal readout cost.

---

## 3. Modular Cnoidal Gauge Forks, Root-Free Quadrature Conservation, Gudermannian Bridge & the $\mathrm{SU}(2)$ Dark-Sector Theorem

### 3.1 The Cnoidal Carrier Lift & The Two-Rail Fork Parameter $d$

M. T. Flatt (*Quantum Yang–Mills Existence, Non-Classical Duality, and the $\Delta_0 = 1/64$ Spectral Mass Gap*, `arXiv:2612.41419`, Dec 29, 2026) replaces the linear harmonic carrier $\cos(kx)$ with the **Jacobi elliptic cnoidal waveform** parameterized by the **fork parameter** $d \in [0, 1/2)$ (cf. KdV cnoidal reservoirs in Marcucci, Caramazza & Shrivastava, `arXiv:2302.01978`; $\phi^4$ solitonic neural constructions in Correa, `arXiv:2605.27568`; and Lax-operator cnoidal flat bands in Miura & Hayakawa, `arXiv:2611.13591`):
$$u(x) = \mathrm{cn}\!\left(kx \;\middle|\; m_{\mathrm{mod}}\right), \qquad m_{\mathrm{mod}} = \frac{1}{2} + d \in \left[\frac{1}{2}, 1\right). \tag{3.1}$$
Differentiating twice yields the exact nonlinear Helmholtz/Duffing ODE:
$$u''(x) = 2k^2 d\,u(x) - 2k^2\!\left(\frac{1}{2} + d\right)u(x)^3. \tag{3.2}$$

Eq. (3.2) exhibits a sharp, physically transparent **phase transition controlled solely by $d$**:
* **Unforked Space ($d = 0, m_{\mathrm{mod}} = 1/2$):** The linear restoring term vanishes ($u'' + k^2 u^3 = 0$), reducing phase dynamics to the quartic lemniscate $V^2 + U^4 = 1$. The Meissner/London penetration depth diverges ($\lambda(0) = (2k^2 d)^{-1/2} = \infty$), the spectral mass gap closes ($\Delta = 0$), and the modular half-life diverges ($t_{1/2}(0) = \infty$). Disturbances propagate globally as massless dispersive waves.
* **Forked Soliton Space ($d > 0$, canonically $d_* = 5/64$ across the $(3,4,5)/64$ $\mathfrak{su}(2)$ Pythagorean rail triplet):** Opening the fork activates a **strictly positive London/Meissner mass gap**, a **finite modular half-life**, and a **strictly positive irreversible Hamiltonian excess** on the modular density state $\rho(d) = \frac{1}{2}\mathbf{1} + dZ$ with modular Hamiltonian $H(d) = h_0(d)\mathbf{1} - \mathrm{artanh}(2d)\,Z$:
  $$\lambda_*^{-2} = 2k^2 d \ge \Delta_0 = \frac{1}{64}, \qquad t_{1/2}(d) = \frac{\ln 2}{2\,\mathrm{artanh}(2d)}, \qquad XS(d) = -\frac{1}{2}\ln(1 - 4d^2) > 0. \tag{3.3}$$

### 3.2 Theorem 1 — Particle–Wave Quadrature Conservation & Root-Free Gudermannian Bridge

**Theorem 1 (Root-Free Quadrature Circle & Stereographic Map).**  
Define the *held soliton occupancy* $\Phi(x) \equiv \mathrm{cn}^2(kx \mid m) \in [0, 1]$ and the *traveling wave-interference quadrature* $\Psi_{\mathrm{wave}}(x) \equiv \mathrm{sn}(kx \mid m)\,\mathrm{cn}(kx \mid m) \in [-\frac{1}{2}, +\frac{1}{2}]$. Then:
1. *(Exact Conservation Law)* For every $x \in \mathbb{R}$ and every elliptic modulus $m \in [0, 1]$:
   $$\Psi_{\mathrm{wave}}^2 = \Phi(1 - \Phi) \iff (2\Phi - 1)^2 + (2\Psi_{\mathrm{wave}})^2 \equiv 1. \tag{3.4}$$
2. *(Gudermannian Quarter-Turn Bridge)* On the fork rail $d \in [0, \frac{1}{2})$, the phase shift $\frac{\pi}{2} - 2a = \arcsin(2d)$ satisfies the exact hyperbolic–circular Gudermannian identity:
   $$\arcsin(2d) = \mathrm{gd}\!\big(\mathrm{artanh}(2d)\big) = 2\arctan\!\Big(e^{\mathrm{artanh}(2d)}\Big) - \frac{\pi}{2}. \tag{3.5}$$
3. *(Zero-SFU Rational Stereographic Parameterization)* For any scalar $u \in [0, 1]$, setting
   $$\sqrt{\Phi} = \frac{2u}{1 + u^2}, \qquad \sqrt{1 - \Phi} = \frac{1 - u^2}{1 + u^2} \tag{3.6}$$
   satisfies $\Phi + (1 - \Phi) \equiv 1$ and $\Psi_{\mathrm{wave}} = \frac{2u(1 - u^2)}{(1 + u^2)^2}$ identically using **only polynomial FMA and scalar division—zero `sqrt` instructions**.

*Proof.* (1) By the fundamental Jacobi identity $\mathrm{sn}^2 + \mathrm{cn}^2 = 1$, $\Psi_{\mathrm{wave}}^2 = \mathrm{sn}^2\mathrm{cn}^2 = (1 - \mathrm{cn}^2)\mathrm{cn}^2 = \Phi(1 - \Phi)$; multiplying by $4$ and rearranging gives $(2\Phi - 1)^2 + 4\Psi_{\mathrm{wave}}^2 = 4\Phi^2 - 4\Phi + 1 + 4\Phi - 4\Phi^2 = 1$. (2) Set $\eta = \mathrm{artanh}(2d)$ so $\tanh\eta = 2d$; by definition of $\mathrm{gd}(\eta)$, $\sin(\mathrm{gd}(\eta)) = \tanh\eta = 2d \implies \mathrm{gd}(\eta) = \arcsin(2d)$. (3) Direct expansion gives $(2u)^2 + (1 - u^2)^2 = 4u^2 + 1 - 2u^2 + u^4 = (1 + u^2)^2$. $\square$

*Physical & Architectural Meaning:* At $\Phi = \frac{1}{2}$ (uncollapsed equilibrium), wave-interference amplitude $|\Psi_{\mathrm{wave}}| = \frac{1}{2}$ is **maximal**. Collapsing onto either discrete particle endpoint ($\Phi \to 1$ committed, or $\Phi \to 0$ rejected) forces $\Psi_{\mathrm{wave}} \to 0$ **identically**. Moreover, Eq. (3.5) directly links Flatt's fork parameter $d$ to `QCPF`'s machine-checked hyperbolic-to-spinor bridge [`GudermannianBridge.lean`](../lean/QCPFInvariants/GudermannianBridge.lean) ($q_0 = \mathrm{sech}(\sqrt{c}\,d_H)$)!

**Cnoidal–Elliptic Langlands Modularity Bridge (`y² = x³ − x` at `d = 0`):**  
The unforked lemniscate cubic $(x + 1)(x - 0)(x - 1) = x^3 - x$ has ordered roots $(e_1, e_2, e_3) = (-1, 0, +1)$ and Legendre elliptic modulus $m_{\mathrm{mod}} = (e_2 - e_1)/(e_3 - e_1) = 1/2$—**literally Flatt's unforked right-hemisphere possibility gauge ($d = 0$)**! Opening the fork shifts the middle root to $2d$ ($m_{\mathrm{mod}} = \frac{1}{2} + d = 37/64$ at Flatt's canonical rail $d = 5/64$). By classical modularity (and the Jacquet–Langlands quaternion correspondence), the prime-residue Frobenius traces $a_p = p - \#E_{\mathrm{aff}}(\mathbb{F}_p)$ of $y^2 = x^3 - x$ match the Fourier coefficients of the weight-2 CM modular cusp form $f \in S_2(\Gamma_0(32))$ identically—machine-checked in `ModularLanglandsAndContextuality.lean` across all `8` `RNS` primes $\{3, 5, 7, 11, 13, 17, 19, 23\}$ (`[0, -2, 0, 0, 6, 2, 0, 0]`). *(Provenance note: the public repository `constantterm/gln` (`Apache-2.0`, Dec 29, 2026) highlights this modularity / multiplicity-one / `WeilMeasure` / `CAT(0)` structure alongside broader `Mathlib`-heavy number-theory claims currently undergoing independent kernel audits; `QCPF` imports zero code from `gln` and proves every algebraic bridge it uses from scratch without `Mathlib`.)*

### 3.3 Theorem 2 — $\mathrm{SU}(2) \to \mathrm{SO}(3)$ Dark-Sector Erasure & Non-Erasable Holonomy

**Theorem 2 (Double-Cover Dark-Sector Theorem; Flatt `arXiv:2612.41419`, Thm. 3.1, Props. 7.13, 7.29, 7.71).**  
Let $U \in \mathrm{SU}(2)$ act on spin-$1/2$ states with fundamental character $\chi_{1/2}(U) = \mathrm{Tr}(U)$ and centre element $Z = -I_2 \in Z(\mathrm{SU}(2))$.
1. Quotienting $\mathrm{SU}(2) \to \mathrm{SO}(3) = \mathrm{SU}(2)/\{\pm I_2\}$ (for instance, applying the Hopf projection $\pi : S^3 \to S^2$, $\pi(U) = U\sigma_3 U^\dagger$) identifies $U \sim -U$ and forces every centre-odd observable ($f(-U) = -f(U)$, including all half-integer spin-$1/2$ characters $\chi_{1/2}$) to vanish identically on the quotient—creating a permanent **dark sector** ($\delta^2 = 1$).
2. In Flatt's lattice/modular Yang–Mills spectrum, the erased twisted $j = 1/2$ sector carries the **lowest physical spectral gap** $\ln(64/63) > 1/64$. Retaining full $\mathrm{SU}(2)$ double-cover transport eliminates the dark sector ($\delta_* = 0$) and preserves $2\pi$ vs. $4\pi$ topological winding (cf. `eSpinor`, Sheng et al., `arXiv:2610.29111`).
3. **$\mathrm{Return} \neq \mathrm{Erasure}$:** Under non-commuting covariant transport ($[D_{\mathrm{op}}, X] = -iA$), traversing a closed loop that returns base coordinates to their origin leaves a nonzero path-dependent holonomy phase and half-weight witness $\eta(w\tau)$—distinguishing "explored and returned" from "never visited."

*Proof.* Under $U \mapsto ZU = -U$, $\pi(-U) = (-U)\sigma_3(-U)^\dagger = U\sigma_3 U^\dagger = \pi(U)$, whereas $\chi_{1/2}(-U) = -\chi_{1/2}(U)$. Hence any function factored through $\pi$ satisfies $g(\pi(U)) = g(\pi(-U))$, yielding identically zero projection onto the $\mathbb{Z}_2$-odd eigenspace of $Z$. For (3), the Wilson holonomy $W(\gamma) = \mathcal{P}\exp(\oint_\gamma A)$ equals $+I_2$ on a trivial loop only when curvature $[D_{\mathrm{op}}, X] = 0$; otherwise $W(\gamma) \in \mathrm{SU}(2) \setminus \{I_2\}$ encodes the enclosed area/context history. $\square$

---

## 4. Master Open-Quantum GKSL / Lindblad Unification, Biphasic Liouville Splitting & Regularized 3-Channel Competing-Hazard Collapse

### 4.1 The Unifying GKSL Master Equation & Quantum Stochastic Walk Bounds

Consider an open spin-$1/2$ working register coupled to three irreversible absorbing decision sinks:
$$\mathcal{H}_{\mathrm{tot}} = \mathcal{H}_{\mathrm{work}} \oplus \mathrm{span}\{|\mathrm{acc}\rangle, |\mathrm{rej}\rangle, |\mathrm{abstain}\rangle\}, \qquad \mathcal{H}_{\mathrm{work}} = \mathbb{C}^2.$$
Define the **subnormalized spinor density operator** (Sirenko, `arXiv:2612.32487`, Dec 19, 2026) directly from the Pauli–Madelung envelope (Eq. 2.6):
$$\tilde{\rho}_{\mathrm{work}} = |\Psi\rangle\langle\Psi| = \Phi\,|q\rangle\langle q| = \frac{\Phi}{2}\big(I + \mathbf{s}\cdot\boldsymbol{\sigma}\big), \qquad \mathrm{Tr}(\tilde{\rho}_{\mathrm{work}}) = \Phi \in [0, 1]. \tag{4.1}$$
Its evolution obeys the **Gorini–Kossakowski–Sudarshan–Lindblad (GKSL)** master equation interpolating via $\omega(t) \in [0, 1]$ (Whitfield, Rodríguez-Rosario & Aspuru-Guzik, 2010; Asano et al., 2011; Martínez-Martínez & Sánchez-Burillo, *Sci. Rep.* 2016; Asano & Khrennikov, `arXiv:2604.18643`):
$$\frac{d\tilde{\rho}}{dt} = -(1 - \omega(t))\,i[H(t), \tilde{\rho}] + \omega(t)\sum_{k} \gamma_k(t)\left(L_k \tilde{\rho} L_k^\dagger - \frac{1}{2}\{L_k^\dagger L_k, \tilde{\rho}\}\right). \tag{4.2}$$

**Proposition 1 (Necessity of the Hybrid Regime $0 < \omega < 1$; Spohn/Evans Convergence).**
1. At $\omega \equiv 0$ (closed Liouville limit), all Liouvillian eigenvalues lie on $i\mathbb{R}$, purity $\mathrm{Tr}(\rho^2)$ is strictly conserved, and trajectories undergo perpetual quasi-periodic oscillation or Anderson/structural localization—never converging to a decision attractor.
2. At $\omega \equiv 1$ (pure classical Markov limit), off-diagonal coherences $\rho_{01}$ decouple from diagonal populations $\rho_{00}, \rho_{11}$. Evolution reduces to Kolmogorov total probability ($\delta_{\mathrm{int}} \equiv 0$), forfeiting order effects, constructive interference, and ballistic $O(N)$ hitting speedups (mixing diffusively as $O(N^2)$).
3. For $0 < \omega < 1$ with irreducible operator algebra $\{H, L_k, L_k^\dagger\}'' = \mathcal{B}(\mathcal{H})$, every nonzero Liouvillian eigenvalue satisfies $\mathrm{Re}(\lambda_j) < 0$, guaranteeing **unique stationary convergence** while permitting finite-time constructive interference beats (Kvam, Busemeyer & Pleskac, *Sci. Rep.* 2021) and environment-assisted quantum transport (ENAQT).

### 4.2 Two-Stage `DIWD` Operator Splitting & Projection onto Flatt's Modular State $\rho(d_n)$

Conflating unitary phase interference and non-Hermitian dissipation inside a single Euler matrix step induces stiffness and collapses wave amplitudes prematurely—a theorem proven recently in Byunggu Yu's **Dual-Interaction Wave Dynamics (`DIWD`, `arXiv:2612.40287`, Dec 2026)** and its sequence architecture **`Padong` (`arXiv:2612.38462`, Dec 2026)**. Remarkably, `Padong` also proves that standard **RoPE Transformer attention logits emerge identically as the frictionless uniform-grid boundary limit ($\gamma_h \to 0^+, \tau_i = i$) of Stage 1 wave interference**.

We therefore enforce strict **biphasic Lie–Trotter/Strang operator splitting** on Eq. (4.2):
* **Stage I — Unitary $\mathrm{SU}(2)$ Interference Sweep ($\omega(t) = 0$):** Apply a product of non-commuting zero-SFU Cayley rotors preserving $\Phi_i = \|\Psi_i\|_2^2$ identically:
  $$\Psi_i^{(t+\frac{1}{2})} = U_{\mathrm{sweep}}\,\Psi_i^{(t)}, \qquad U_{\mathrm{sweep}} = \prod_{s} \mathrm{cay}\!\left(\tfrac{1}{2}\Delta t\,\mathbf{w}_s\right) \in \mathrm{SU}(2), \qquad \|\Psi_i^{(t+\frac{1}{2})}\|_2^2 \equiv \Phi_i^{(t)}. \tag{4.3}$$
* **Stage II-A — Axial Dephasing onto Flatt's Two-State Modular Density Matrix:** Switching on axial dephasing $L_\phi = Z$ ($\gamma_\phi \gg \gamma_\pm$) damps off-diagonal transverse coherences $r_x, r_y$ at rate $2\gamma_\phi$ while preserving longitudinal polarization $2d_n = \mathrm{Tr}(Z\,U_{\mathrm{sweep}}\rho_0 U_{\mathrm{sweep}}^\dagger) \in [-1, 1]$, projecting $\rho_{\mathrm{work}}$ directly onto **Flatt's modular two-state density matrix** (`arXiv:2612.41419`; identical to the equal-prior two-state contextual discrimination ensemble in Flatt & Bae, *New J. Phys.* 28:044509, 2026, `arXiv:2511.04100`):
  $$\rho(d_n) = \frac{1}{2}I + d_n Z = \begin{pmatrix} \frac{1}{2} + d_n & 0 \\ 0 & \frac{1}{2} - d_n \end{pmatrix}, \qquad d_n \in \left[-\frac{1}{2}, +\frac{1}{2}\right]. \tag{4.4}$$

### 4.3 Theorem 3 — Schedule-Invariant Born-Rule Competing-Hazard Collapse

**Theorem 3 (Schedule-Invariant Born Rule).**  
Let $K$ mutually exclusive candidate hypotheses carry normalized Madelung occupancies $\Phi_k = \|\Psi_k\|_2^2 \ge 0$ with $\sum_{k=1}^K \Phi_k = 1$, held invariant during Stage I unitary precession ($\frac{d}{dt}\Phi_k = 0$). Couple each mode to an absorbing collapse sink with cause-specific hazard rate $h_k(t) = d(t)\,\Phi_k$, where $d(t) \ge 0$ is any non-negative collapse drive (e.g., endogenous Woinowsky–Krieger tension or cnoidal fork opening) satisfying $\int_0^\infty d(t)\,dt = \infty$. Then the probability that hypothesis $k$ collapses first is **exact Born probability, independent of the shape or speed of $d(t)$**:
$$P(\text{collapse} \to k) = \Phi_k = \|\Psi_k\|_2^2. \tag{4.5}$$

*Proof.* Define cumulative total hazard $H(t) = \int_0^t \sum_{m=1}^K h_m(\tau)\,d\tau = \left(\sum_{m=1}^K \Phi_m\right)\int_0^t d(\tau)\,d\tau = \int_0^t d(\tau)\,d\tau$. By competing-risks survival calculus:
$$P(\text{collapse} \to k) = \int_0^\infty h_k(t)\,e^{-H(t)}\,dt = \Phi_k \int_0^\infty d(t)\,e^{-\int_0^t d(\tau)\,d\tau}\,dt = \Phi_k \Big[-e^{-H(t)}\Big]_0^\infty = \Phi_k (1 - 0) = \|\Psi_k\|_2^2. \quad \square$$

### 4.4 Theorem 4 — Cem Say's $O(1)$-Space `2QCFA` Quantum Advantage & Bounded-Horizon 3-Channel GKSL Regularization

A. C. Cem Say (`arXiv:2612.42871`, Dec 2026) resolved a major open problem posed by Bertoni, Bianchi & D'Alessandro (2012), proving unconditionally:
$$\mathrm{BPTISP}\!\big(n^{O(1)}, o(\log n)\big) \;\subsetneq\; \mathrm{BQTISP}\!\big(n^{O(1)}, o(\log n)\big) \tag{4.6}$$
using **1-qubit ($O(n^3)$) and 2-qubit ($O(n^2)$) Two-Way Quantum-Classical Finite Automata (2QCFAs)** (Ambainis & Watrous, *Theor. Comput. Sci.* 2002; Yakaryılmaz & Say, *Fundam. Inform.* 2013) recognizing the non-context-free unary language $\mathrm{FIBONACCI} = L_{f, <5/2}$, where $f(a^n) = n^2\sin^2(\pi n\varphi)$ with golden ratio $\varphi = \frac{1+\sqrt{5}}{2}$.

*Why 1 Spinor Defeats Every $o(\log n)$-Space Classical Stochastic Network:*  
A single sweep applies $R(\pi\varphi)^n |0\rangle$, producing amplitude $\sin(\pi n\varphi)$—whose near-resonance magnitude $p_n = \sin^2(\pi n\varphi) = \Theta(1/n^2)$ is undetectable by 1-shot softmax/sampling without an $O(\log n)$-bit counter (or exploding inverse temperature $\beta = \Omega(n^2)$). Instead, couple $\rho(d_n)$ (Eq. 4.4) to two competing absorbing GKSL jump channels:
$$L_a = |\mathrm{acc}\rangle\langle 0| \;\;(\text{rate } \gamma_a), \qquad L_b = |\mathrm{rej}\rangle\langle 1| \;\;(\text{rate } \gamma_b), \tag{4.7}$$
with per-round hazards $a_n = \kappa_a(\frac{1}{2} + d_n)$ (e.g., $\frac{1}{2}\sin^2(\pi n\varphi)$) and $b_n = \kappa_b(\frac{1}{2} - d_n)$ (diffusion baseline $\frac{1}{2n^2}$). Repeating uncollapsed rounds (probability $1 - a_n - b_n$) sums the geometric series (equivalently integrating the continuous-time GKSL survival equation $\dot{\Phi} = -(\Gamma_a + \Gamma_b)\Phi$):
$$Q_n = \sum_{j=0}^{\infty} (1 - a_n - b_n)^j a_n = \frac{a_n}{a_n + b_n} = \frac{n^2\sin^2(\pi n\varphi)}{1 + n^2\sin^2(\pi n\varphi)}. \tag{4.8}$$
In the **non-resetting coherent multi-sweep variant** (Say, §4.1), retaining the spinor state across $J \sim \mathrm{Geom}(q_n)$ sweeps converts the loop into a **Fabry–Pérot / Airy interference resonator**:
$$P_n = \frac{(2 - q_n)\sin^2\theta_n}{q_n^2 + 4(1 - q_n)\sin^2\theta_n} \approx \frac{2f(a^n)}{1 + 4f(a^n)}. \tag{4.9}$$

**Theorem 4 (Finite-Horizon 3-Channel GKSL Regularization for Real-Time Hardware).**  
Unregularized Eq. (4.8) has expected halting time $\mathbb{E}[T_{\mathrm{halt}}] = (a_n + b_n)^{-1} = \Theta(n^2)$ and develops a $0/0$ singularity as $a_n, b_n \to 0^+$, violating bounded-generator minimum state-conversion time bounds (Fernández de Bobadilla et al., `arXiv:2612.31474`, Dec 18, 2026). Augment Eq. (4.7) with a third irreversible abstention leak channel $L_0 = |\mathrm{abstain}\rangle\langle\mathrm{work}|$ of strictly positive rate $\gamma_0 > 0$ (modulated by neuromodulatory `5-HT` patience / `NE` urgency) and integrate to finite loop horizon $T = K\Delta t$:
$$Q_{n,\mathrm{acc}}^{(T)} = \frac{a_n}{a_n + b_n + \gamma_0}\Big(1 - e^{-(a_n + b_n + \gamma_0)T}\Big), \qquad Q_{n,\mathrm{rej}}^{(T)} = \frac{b_n}{a_n + b_n + \gamma_0}\Big(1 - e^{-(a_n + b_n + \gamma_0)T}\Big),$$
$$P_{\mathrm{abstain}}^{(T)} = \frac{\gamma_0}{a_n + b_n + \gamma_0} + \frac{a_n + b_n}{a_n + b_n + \gamma_0}\,e^{-(a_n + b_n + \gamma_0)T} \equiv 1 - Q_{n,\mathrm{acc}}^{(T)} - Q_{n,\mathrm{rej}}^{(T)}. \tag{4.10}$$

*Properties:* (i) Globally smooth, Lipschitz-bounded denominator $\ge \gamma_0 > 0$; (ii) Exact probability simplex conservation; (iii) Recovers Cem Say's Eq. (4.8) identically as $T \to \infty, \gamma_0 \to 0^+$; (iv) Unifies Flatt & Bae's (`arXiv:2511.04100`) **3-outcome unambiguous / maximum-confidence discrimination** with **Active Inference `EFE`**: high $P_{\mathrm{abstain}}^{(T)}$ mathematically flags an inconclusive quantum measurement and triggers an epistemic query (`"?"` / `"where"`) or exploratory saccade instead of hallucinating! Furthermore, adopting the sub-unit quaternion resonance kernel from `WeilMeasure` (`constantterm/gln`):
$$W_{\mathrm{Weil}}(\Psi) = \frac{\|\Psi\|_2^2}{\|1 - \Psi\|_2^2} = \frac{\Phi}{(1 - \psi_w)^2 + \psi_x^2 + \psi_y^2 + \psi_z^2}, \qquad \|1 + \Psi\|_2^2 - \|1 - \Psi\|_2^2 = 4\psi_w = 2\chi_{1/2}(\Psi), \tag{4.10b}$$
gives a globally nonsingular, `0`-SFU (`5` FMAs + `1` div) Fabry–Pérot / Airy peak readout for sub-unit `2QCFA` spinors ($\Phi < 1$) while directly extracting the $\mathbb{Z}_2$-odd spin-$1/2$ sign erased by `SO(3)` Hopf quotienting (`ModularLanglandsAndContextuality.lean`). *(Formally verified in Lean `4.14.0` under [`../lean/QCPFInvariants/`](../lean/QCPFInvariants/README.md): 3-channel simplex conservation, schedule-invariant Born odds, 8-fold range-halved rational cubic survival bounds, single-division radial trapping, $\mathrm{SU}(2)\to\mathrm{SO}(3)$ dark-sector erasure, L5 BAC zero-hallucination, pure-integer $\mathcal{Cl}_{1,3}$, `6-of-8` `RRNS`, `CAT(0)` 4-cycle detection, Genesis Method 2 prime-tension anti-buckling, and Cayley–Schur passivity defect.)*

### 4.5 Drift-Free Physical Halting: `Loop-PNN` Order Parameter + Anselmi Dead-Zone Bifurcation

Learned scalar halting gates (e.g., ACT / RL exit heads; cf. `PonderNet`, `arXiv:2107.05407`) systematically drift into degenerate shallow-exit or infinite-loop collapse over training. **`Loop-PNN`** (Yue Zhang, `arXiv:2612.26501`, Dec 2026) proves that halting on the bounded physical **Kuramoto–Lohe order parameter** eliminates gate drift entirely (while **`LiTe`**, Ju & Lee, `arXiv:2612.12575`, Dec 2026, confirms a simple linear probe on frozen trajectories cuts loop steps by 30–73% without destabilizing backbones). We couple $r(t)$ directly to the **Woinowsky–Krieger nonlocal quadrature tension** $E_{\mathrm{WK}}(t)$ and **Anselmi's (`arXiv:2611.38168`, Nov 2026) repulsive midpoint dead-zone flow**:
$$r(t) = \left\|\frac{\sum_i \Phi_i q_i}{\sum_i \Phi_i}\right\|_2 \in [0, 1], \qquad E_{\mathrm{WK}}(t) = \frac{1}{N_c}\sum_{i=1}^{N_c}\Phi_i(1 - \Phi_i) \in \left[0, \tfrac{1}{4}\right],$$
$$\dot{\Phi}_i = d(t)\,\Phi_i(1 - \Phi_i)\big(2\Phi_i - 1 + \eta_i\big), \qquad d(t) = d_{\max}\,\mathrm{ReLU}\!\big(r(t) - r_{\mathrm{crit}}\big) + d_{\mathrm{fork}}, \tag{4.11}$$
where $\eta_i$ is the local resonant wave-bus evidence margin. While $r(t) < r_{\mathrm{crit}}$ and $d_{\mathrm{fork}} \approx 0$, $\Phi_i$ hovers in the high-coherence interior ($\Psi_{\mathrm{wave},i}^2 > 0$). Once phase-lock breaches $r_{\mathrm{crit}}$ (or exogenous shock forces $d_{\mathrm{fork}} > 0$), Eq. (4.11) undergoes an **autocatalytic topological phase transition** (Anselmi, `arXiv:2611.38168`) snapping $\Phi_i \to \{0, 1\}$, sending $\Psi_{\mathrm{wave},i}^2 \to 0$ identically and halting smoothly!

---

## 5. Non-Commutative Quantum-Like Cognition & Late-2026 Algebraic/Dynamical Expressivity Theorems

### 5.1 Four Cognitive Laws Violating Classical Kolmogorov / Markov Probability

Because incompatible cognitive contexts correspond to **non-commuting projectors** $[P_A, P_B] \neq 0$, a single $d$-dimensional complex spinor ($d = 2 \implies 3$ Bloch parameters) encodes an uncountable continuum of incompatible contexts via $\mathrm{SU}(d)$ rotations—whereas classical Markov history tables scale as $\Omega(m^K)$:

1. **Disjunction Effects & Sure-Thing Violations** (Busemeyer, Wang & Townsend, 2006; Pothos & Busemeyer, 2009, *BBS* 2013, *Annu. Rev. Psychol.* 2022; Busemeyer & Bruza, 2012/2nd ed. Nov 2024):
   $$P_{\mathrm{uncond}}(B) = \underbrace{P(A_1)P(B\mid A_1) + P(A_2)P(B\mid A_2)}_{\text{Classical Kolmogorov LTP}} + \underbrace{2\,\mathrm{Re}\langle\psi|P_{A_1}P_B P_{A_2}|\psi\rangle}_{\delta_{\mathrm{int}}(A,B) = 2\sqrt{P_1 P_2}\cos\theta}. \tag{5.1}$$
   Destructive interference ($\cos\theta < 0$) allows $P_{\mathrm{uncond}}(B) < \min(P(B\mid A_1), P(B\mid A_2))$.
2. **Non-Commutative Cue-Order Effects & The Parameter-Free `QQ` Equality** (Wang, Solloway, Shiffrin & Busemeyer, *PNAS* 2014; Basu, `QSDD` `arXiv:2610.07336`, Oct 2026; Kanjilal & Catani, `arXiv:2612.32535`, Dec 19, 2026; Robert et al., `arXiv:2612.42128`, Dec 2026):
   Under sequential Lüders updates with $[P_A, P_B] \neq 0$, $P(A_y, B_n) \neq P(B_n, A_y)$, yet *for every $\rho$ and every Hilbert dimension $d$*, the commutator identity enforces:
   $$q_{\mathrm{QQ}} \triangleq \big[P(A_y, B_n) + P(A_n, B_y)\big] - \big[P(B_y, A_n) + P(B_n, A_y)\big] \equiv 0. \tag{5.2}$$
   Verified across 70 surveys ($N > 60{,}000$) and recently demonstrated in spatial navigation (`QSDD`, Basu `arXiv:2610.07336`: 5-parameter CPTP qubit outperforming 7-parameter logistic baselines with 0% false positives on classical ground truth). *(Formally machine-checked for arbitrary sub-unit $\mathbb{C}^2$ Pauli–Madelung spinors—along with a non-trivial cue-order asymmetry witness—in `CompetingHazardAndQQ.lean` under [`../lean/QCPFInvariants/`](../lean/QCPFInvariants/README.md); note that intermediate unit renormalization between sequential projections breaks $q_{\mathrm{QQ}} \equiv 0$.)*
3. **Conceptual Combination Interference & Contextuality-by-Default (CbD)** (Aerts, *J. Math. Psychol.* 2009; Dzhafarov & Kujala, 2016, 2017; 2026):
   Superposed concept states produce overextension ($\mu_{A\vee B}(x) > \max(\mu_A, \mu_B)$) and underextension via $\sqrt{\mu_A\mu_B}\cos\phi(x)$. Under signaling ($\mathbb{E}[R_q^c] \neq \mathbb{E}[R_q^{c'}]$), Dzhafarov's CbD proves genuine non-Kolmogorov contextuality iff:
   $$S_{\max}(\mathcal{R}_n) - \Delta_0 > n - 2, \qquad \Delta_0 = \sum_{i=1}^n\big|\mathbb{E}[R_i^i] - \mathbb{E}[R_i^{i\ominus 1}]\big|. \tag{5.3}$$
4. **Multistable Perceptual Reversal, Necker–Zeno Law & Leggett–Garg Violation** (Atmanspacher, Filk & Römer, 2004; Atmanspacher & Filk, 2010):
   A bistable percept driven by $H = g\sigma_x$ probed every $\Delta T$ obeys $\langle T_{\mathrm{res}}\rangle = \frac{1}{g^2\Delta T}$ and violates macrorealism's Leggett–Garg inequality $K_{\mathrm{LG}} = C(t_1,t_2) + C(t_2,t_3) - C(t_1,t_3) \le 1$ by reaching $K_{\mathrm{LG}}^{\mathrm{QM}} = \frac{3}{2} > 1$. Moreover, halting-time distributions distinguish quantum/competing-hazard dynamics from classical Markov processes (van Valkenhoef, Schuman, Kriegeskorte & Walther, `arXiv:2610.23607`, Oct 2026).

Recent late-2026 ML work confirms these primitives yield concrete performance wins on classical GPUs: **`DMRL`** density-matrix RL policies (Ho, `arXiv:2610.17214`), density-matrix spectral MoE routing (Niu, `arXiv:2612.29460`), **`Born-FTT`** density estimation (Feng, `arXiv:2612.04912`), symplectic **Quantum Bayes Neurons** (Escrig & Martin-Delgado, `arXiv:2612.35082`), and Lean-4-verified $O(1)$-storage **complex quadratic boundary neurons** solving XOR without hidden layers (Dağlı, Dağlı & Dağlı, `arXiv:2612.10752`).

### 5.2 Four Late-2026 Dynamical & Algebraic Expressivity Theorems for Spinor-Oscillator Networks

Cross-checking our Pauli–Madelung synthesis against late-2026 oscillatory, Lie-SSM, and sheaf ML literature reveals **four critical theorems and failure-mode fixes**:

1. **Resolution of AKOrN's *"Grouping as Smoothing"* Obstruction (Miyato et al., ICLR 2025 Oral `arXiv:2410.13821`; Ilanyan, NeurIPS 2026):**
   AKOrN stores *both* object-group binding and local feature identity on the same unit sphere $S^{N-1}$ under diffusive Kuramoto consensus. Harry Ilanyan (NeurIPS 2026) proved this acts as a **graph low-pass filter**, erasing fine local material/appearance features as object-discovery (`FG-ARI`) improves. Factorizing $\Psi_i = \sqrt{\Phi_i}\,q_i$ **decouples slot-occupancy collapse ($\Phi_i \to \{0,1\}$) from geometric content/phase ($q_i \in \mathrm{SU}(2)$)**—eliminating consensus smoothing erasure!
2. **Jia's Krohn–Rhodes Obstruction & Depth-2 Semidirect $\mathrm{SU}(2)$ Cascade Theorem (Zeyu Jia, `arXiv:2610.00329`, Oct 2026):**
   Using o-minimal cylindrical flag collars, Jia proves that **single-layer contracting $\mathrm{SO}(3)^m, \mathrm{SU}(2)^m$, and $\mathrm{SO}(4)^m$ heads cannot track non-solvable $S_5$ word transitions** (blocked by odd-prime Sylow abelianity and exponent-30 commutator identities). However, a **Depth-2 semidirect / Schreier 2-cocycle $\mathrm{SU}(2)$ cascade** (here: the global `GHRR` wave field multiplicatively conjugating/gating the Lie generators $\Omega_i$ of receiving `Holospheres`) resolves $S_5$ and binary icosahedral $2I \cong \mathrm{SL}_2(\mathbb{F}_5) \subset \mathrm{SU}(2)$ in $O(\log T)$ parallel depth, with local Polyak–Łojasiewicz convergence guaranteed inside the step-angle cone **$\theta_{\max} < \pi$** (reinforced by `RLD`'s Step-1 overshoot rectifier, Liu et al., `arXiv:2611.37814`, Nov 2026, eliminating `-80.7%` OOD loop collapse!).
3. **Ikeda's Odd-Stencil Reflection-Symmetry Theorem (Harukuni Ikeda, `arXiv:2612.33099`, Dec 2026):**
   Even with hyperuniform frequency spacing and complete frequency locking, nonlinear phase shifts destroy long-range phase order in 1D coupled Kuramoto chains for **even** block sizes ($n \ge 4$), cancelling **only for odd $n$ ($n = 3, 5, \dots$)** via local reflection symmetry. Consequently, all spatial fusion and wave stencils (e.g., Panum stereo disparity, graph stencils) **must use odd width**!
4. **Winfree Symmetry Breaking & Readout Feedback Escape (`WONN`, Dai & Song, `arXiv:2605.20922`, NeurIPS 2026 Spotlight; O'Keeffe, `arXiv:2610.21271`; `RoFB`, Kamiya et al., `arXiv:2608.24136`):**
   Pure difference-phase Kuramoto coupling $\sin(\theta_j - \theta_i)$ preserves global shift invariance and admits non-synchronous twisted chimera traps even at $>69\%$ graph density (O'Keeffe, Oct 2026). Adding a **Winfree symmetry-breaking anchor term** ($\sin(\theta_j + \theta_i)$ / input anchor $\mathbf{c}_i$) plus **`RoFB` envelope-weighted pairwise feedback** ($\langle\Psi_i, \Psi_j\rangle = \sqrt{\Phi_i\Phi_j}\langle q_i, q_j\rangle$, suppressing frustrated metastable plateaus on hard constraint reasoning) yields ImageNet- and Maze-hard-scale synchronization without extra parameters.

*(On the memory side, **`FLINT`+`EGAM`** [Lee, Lee & Yang, `arXiv:2612.38664`, ICLR 2027], **`Delta-Softmax`** [Guo et al., `arXiv:2612.20844`], **`EdgeRock-4B`** [Xiao, `arXiv:2612.10981`], **Quantum HiPPO-FouT** [Ebrahimi, `arXiv:2612.26402`, showing $\|A_F\|_2 = \Theta(N)$ vs. Legendre $\Theta(N^2)$], **S-Hop phase-kernel DAM** [Zhao & Tang, `arXiv:2610.21493`], and **1-hop local cyclic learning** [Katayose, `arXiv:2612.12218`] corroborate that sparse event-triggered orthogonal Householder reflections paired with phase-kernel associative hubs achieve exact $O(1)$ scaling without BPTT.)*

---

## 6. Neurobiological Isomorphism & True Bilateral Dual-Hemisphere Gauge Architecture

### 6.1 Ephaptic Circular Causality, Glial Impedance Knob & Cortical Traveling Waves

Endogenous mesoscale electric fields ($\sim 1\text{–}2\text{ mV/mm}$) actively entrain slow oscillations (Fröhlich & McCormick, *Neuron* 2010), phase-lock sub-threshold neurons without synaptic drive (Anastassiou et al., *Nat. Neurosci.* 2011), and self-propagate across complete physical hippocampal transections (Chiang et al., *J. Physiol.* 2019). Applying Haken's synergetics to primate PFC working-memory recordings, **Pinotsis & Miller (*Prog. Neurobiol.* 2023; *Cereb. Cortex* 2023, `bhad251`; *Cereb. Cortex* 2026, `bhag098`)** proved that while individual spiking patterns drift trial-to-trial, the emergent mesoscale electric field $\mathbf{E}(\mathbf{x}, t)$ stays low-dimensional and exerts **stronger top-down Granger-causal slaving over neurons than neurons exert bottom-up**—physically realizing Korobochka's bilinear field–soliton circular causality $F^{\mu\nu} \otimes S_e[\psi]$!

Crucially, **Deng, Nedergaard, Ding et al. (*Neuron*, Sept 2, 2026)** discovered that locus coeruleus norepinephrine ($\alpha_1$-AR) physically **swells cortical astrocytes during Wakefulness** (shrinking extracellular volume fraction $\alpha_{\mathrm{ECS}}$), **shrinks them in NREM**, and **shrinks them maximally in REM** (cf. Zhang et al., Dec 1, 2026 on arousal-coupled entorhinal astrocytic waves). By porous-medium Ohm's law, extracellular resistivity scales as $1/\alpha_{\mathrm{ECS}}$, turning astrocytic volume into a physical gain knob on ephaptic field slaving:
$$g_{\mathrm{eph}}(\text{state}) \propto \frac{1}{\alpha_{\mathrm{ECS}}(\mathrm{NE})} \implies g_{\mathrm{eph}}^{\mathrm{Wake}} > g_{\mathrm{eph}}^{\mathrm{NREM}} > g_{\mathrm{eph}}^{\mathrm{REM}}. \tag{6.1}$$
High $g_{\mathrm{eph}}^{\mathrm{Wake}}$ enforces Pinotsis–Miller "guard rails" during active working memory; minimal $g_{\mathrm{eph}}^{\mathrm{REM}}$ releases field slaving so REM resonators explore non-local creative recombinations.

### 6.2 Causal-Asymmetric Layer-5 BAC Coincidence Collapse & Single-Shot Neocortical BTSP

A naive symmetric bilinear product $A^\mu \Psi_\mu$ risks **top-down hallucination**: strong prefrontal expectation $A^\mu$ could ignite output even when bottom-up sensory evidence $\Psi_{\mathrm{basal}} = 0$. Biology solves this via **Layer-5b pyramidal BAC (Backpropagation-Activated $\mathrm{Ca}^{2+}$) coincidence detection** (Larkum, Zhu & Sakmann, *Nature* 1999; Larkum, *TINS* 2013; Takahashi et al., *Science* 2016; Suzuki & Larkum, *Cell* 2020; Maristany de Las Casas & Larkum, *Science* May 2026), gated by **Layer-6b orexinergic arousal** (Zolnik, Eickholt, Molnár & Larkum, *Neuron* Feb 2026) and **superficial L2/3 PING gamma timing** (Brandt, McCarthy & Kopell, Dec 3, 2026):
$$\Psi_{\mathrm{out}} = \Psi_{\mathrm{basal}} \cdot \Big(1 + g_{\mathrm{BAC}}(\mathrm{L6b})\,\Theta\!\big(\langle \mathrm{bAP}(\Psi_{\mathrm{basal}}),\, A_{\mathrm{L1}}^{\mathrm{apical}} \rangle \cdot \Gamma_{\mathrm{PING}}(\omega_\gamma) - \theta_{\mathrm{Ca}}\big)\Big). \tag{6.2}$$
When $\Psi_{\mathrm{basal}} = 0$, Eq. (6.2) produces **exact zero burst output** (matching spontaneous $10\text{–}30\text{ Hz}$ marmoset MT traveling waves gating faint target detection *with zero false-alarm increase*; Davis, Muller, Martinez-Trujillo, Sejnowski & Reynolds, *Nature* 2020). Setting $g_{\mathrm{BAC}} \to 0$ reproduces **anesthetic/NREM apical decoupling** (Suzuki & Larkum, 2020).

**Late-December 2026 Breakthrough — Collapse *Is* the Single-Shot Write Gate:**  
On **December 23, 2026**, Yaeger, Mojica Soto-Albors, Liu, Beltramini & Harnett (*Nature*, `doi:10.1038/s41586-026-11327-4`) proved that adult neocortical Layer-5 dendritic $\mathrm{Ca}^{2+}$ plateau potentials ($50\text{ ms}$–$1.5\text{ s}$) drive **single-shot Behavioral Timescale Synaptic Plasticity (BTSP)** directly inside neocortex (extending hippocampal BTSP, Bittner et al., *Science* 2017; with plateau instruction timing driving competitive depression, Kurth & Asabuki, Nov 27, 2026; and local dendritic-gated RNN learning matching BPTT, Scardecchia & Zecchina, `arXiv:2612.30184`, Dec 2026). Thus, crossing the BAC collapse threshold at $t^*$ *simultaneously* commits the $d > 0$ soliton state **and** collapses a seconds-wide asymmetric eligibility window into a local rank-1 weight update!

### 6.3 Thalamocortical Fork, MD Context Bottleneck, Spatial Stencils, Abrikosov Vortices & Schrödinger-Bridge Sweeps

1. **Core/Matrix Thalamus, $I_T$ Burst/Tonic Fork & MD Bottleneck:** Core ($\mathrm{PV}^+$) thalamus drives precise middle-layer content (coupled to cerebellar error credit), while Matrix ($\mathrm{CB}^+$) thalamus modulates Layer-1 apical tufts (coupled to basal-ganglia reward credit; Sherman & Guillery, 2006; Shine, *Prog. Neurobiol.* 2021; Tanno et al., Oct 2, 2026). Hyperpolarized T-type $\mathrm{Ca}^{2+}$ ($I_T$) bursts implement the **exogenous "wake-up" fork pop-out**, whereas **Mediodorsal (MD) Thalamus** acts as a low-dimensional latent-context compression bottleneck (Liu, Wang, Hwang & Halassa, *Neuron*, Dec 7, 2026), recruiting TRN surround inhibition (Wimmer & Halassa, *Nature* 2015) and emitting $10\text{–}30\text{ Hz}$ inhibitory **spatial stencils** (Chen, Brincat, Lundqvist, Loonis, Warden & Miller, *Curr. Biol.*, Jan 2026) that route sensory content with zero weight updates.
2. **Non-Geometric Corticothalamic Dispersion & Abrikosov Spiral Vortices:** Macroscale wave geometry tracks cortical Laplace–Beltrami eigenmodes (Pang et al., *Nature* 2023; Qi et al., Dec 21, 2026, scaling allometrically across mice, rats, **marmosets**, and humans), while **Hamilton, Pang, Breakspear & Roberts (Dec 22, 2026)** prove temporal dispersion departs systematically due to **corticothalamic loop delays $\tau_{\mathrm{TC}}$**. Attention traveling waves dynamically inherit the attended sensory carrier frequency (theta for auditory, alpha for visual; Kong & Dugué, Nov/Dec 2026; Broschard & Miller, *Cell Rep.* Nov 2026). Crucially, **`FOCUS`** (Das, Zhang, Zabeh, Ermentrout & Jacobs, Oct 10, 2026) reveals that spatial frequency gradients mask **rotating phase-singularity spirals** ($\oint \nabla\theta\cdot d\mathbf{l} = \pm 2\pi$) whose centers relocate between `ENCODE` and `RETRIEVE`—the exact neural analog of **Abrikosov flux vortices** in a London/Meissner superconductor, where the gap vanishes at the core ($d(\mathbf{r}_0) = 0$) to admit flux while screening distractors outside!
3. **Hippocampal $8\text{ Hz}$ Future Cycling as a Schrödinger-Bridge Sampler:** Approaching bifurcations, hippocampal CA1/CA3 alternates at $8\text{ Hz}$ between mutually exclusive possible futures (Kay, Chung, Sosa, Schor & Frank, *Cell* 2020) via hardwired left–right-alternating $\sim 10\text{ Hz}$ theta sonar sweeps (Vollan, Gardner, Moser & Moser, *Nature* 2025), which narrow smoothly into a forward spotlight during voluntary pursuit (Vollan et al., Jan 2026). **He, Wu, Cai, Fang & Wu (`arXiv:2612.02373`, Dec 2026)** prove this computes an endpoint-constrained **Schrödinger Bridge** $\min_{\mathbb{P}} D_{\mathrm{KL}}(\mathbb{P}\|\mathbb{P}_0)$, where backward wave relaxation computes a goal-reachability potential $\hat{\varphi}_{\mathrm{goal}}(x)$ twisting forward sweep probabilities:
   $$P^{\mathrm{SB}}(x' \mid x) \propto P_0(x' \mid x)\,\hat{\varphi}_{\mathrm{goal}}(x'), \tag{6.3}$$
   with theta-gamma PAC tracking goal distance (Huang et al., Oct 8, 2026) and unchosen sweeps leaking sub-threshold into **Superior Colliculus** turn neurons for micro-deliberative gaze pre-tensioning (Wilhite, Frank & Scanziani, June 2026).
4. **Coordinate-Free Causal-Diamond Metric Reconstruction, Event-Driven Proper Time ($\Delta\tau_{\mathrm{cog}}$) & Gibbons–Solodukhin Curvature Sensing:**
   Foundational Lorentzian geometry—summarized by Sorkin's dictum ***"Order + Number = Geometry"***—proves that observers need neither coordinates, rulers, nor external clocks to reconstruct spacetime. First, **Zeeman (1964)**, **Hawking, King & McCarthy (*J. Math. Phys.* 1976)**, and **Malament (*J. Math. Phys.* 1977)** proved that knowing *only* causal partial order $p \prec q$ fixes `9/10` of a `3+1D` metric up to a local conformal scale $g'_{\mu\nu} = \Omega^2(x)\,g_{\mu\nu}$. Second, **Myrheim (1978)** and **Bombelli, Lee, Meyer & Sorkin (*Phys. Rev. Lett.* 1987)** proved that calibrated event volume in an Alexandrov causal diamond $I(p,q) = J^+(p) \cap J^-(q)$ transforms as $dV' = \Omega^n\,dV$, fixing $\Omega(x)$ and recovering proper time directly ($V_{1+1} = \tau^2/2 \implies \tau = \sqrt{2V}$; $V_{3+1} = \pi\tau^4/24 \implies \tau = (24V/\pi)^{1/4}$). Third, **Gibbons & Solodukhin (*Phys. Lett. B* 2007)** and **Roy, Sinha & Surya (*Phys. Rev. D* 2013)** proved that volume deviations from flat space measure local Ricci curvature at $O(\tau^6)$ and vacuum gravitational-wave Weyl tidal curvature at $O(\tau^8)$.

   This exposes why pure unit-norm networks ($\|q_i\|_2 \equiv 1$, conformal Möbius group $\mathrm{Conf}(S^2) \cong \mathrm{SO}^+(1,3)$) capture *conformal causal cones* while discarding $\Omega$: pairing causal-asymmetric L5 BAC lightcone gating ($\Psi_{\mathrm{basal}} = 0 \implies \Psi_{\mathrm{out}} = 0$) with calibrated Pauli–Madelung density $\Phi_i$ restores both halves. On the hippocampal Schrödinger Bridge (Eq. 6.3), the overlap of the forward cone $\Phi_{\mathrm{fwd}}(x \mid e_p)$ ($J^+(e_p)$) and backward goal cone $\Phi_{\mathrm{bwd}}(e_q \mid x)$ ($J^-(e_q)$) *is* the cognitive causal diamond $I(e_p, e_q)$, yielding:
   $$V_\diamond(e_p, e_q) = \frac{1}{N_{\mathrm{grid}}}\sum_{x=1}^{N_{\mathrm{grid}}} \Phi_{\mathrm{fwd}}(x \mid e_p)\,\Phi_{\mathrm{bwd}}(e_q \mid x), \qquad \Delta\tau_{\mathrm{cog}} = \big(c_d\,V_\diamond\big)^{1/d}, \qquad \kappa_\diamond = 1 - \frac{V_\diamond}{V_{\mathrm{flat}}(\tau) + \epsilon}. \tag{6.3b}$$
   Two immediate zero-VRAM architectural gains follow: **(i)** pacing the `RNS-FHRR` episodic phase clock (`RNSClockPeriod.lean`) and L5 BTSP eligibility decay by $\Delta\tau_{\mathrm{cog}}$ rather than wall-clock frame count prevents idle blank-wall ticks ($V_\diamond \approx 0$) from washing out working memory while sharpening resolution during dense causal bursts (matching human subjective time perception; Sherman, Fountas, Seth & Roseboom, *Nat. Hum. Behav.* 2022); and **(ii)** under pixel-only `StrictPixelProxy` (`0` oracle `(x, y, z)` coordinates), $\kappa_\diamond > 0$ detects walls, slatted fences, and social bottlenecks pinching causal paths while $\kappa_\diamond < 0$ flags open multi-path arenas.

**4. Genesis Half-Order Warburg Impedance, Prime Zero-Tension Granules, Anti-Buckling Ligaments & Cayley–Schur Passivity (P. S. H. S / `@pshs04` & Cole Studer / `@photoncmndr`, Dec 2026):**  
Synthesizing *The Genesis Operator, Method 2, and Finite-Horizon Spectral Ball Certification* (`mariobro-3/poincare-ecog`, `MIT`, Dec 2026) resolves four concrete wave-network design questions without assuming an infinite-horizon Riemann Hypothesis proof (finite-horizon positivity is certified through $L \le 1.35\text{–}1.50$; uniform $L \to \infty$ remains open):
- **Constant-Phase Warburg $s^{-1/2}$ (`-45°`) Dendritic Cable Impedance:** At its self-dual bisector $\gamma = 1/2$, $H(s) = K^{\text{\ae}} s^{-1/2}$ has $|H(i\omega)| \propto \omega^{-1/2}$ and $\arg H(i\omega) = -\pi/4$ at *every* frequency—matching both electrochemical Warburg diffusion and passive RC dendritic / extracellular-cleft cable transfer impedance (Rall, 1959; Bédard & Destexhe, *Biophys. J.* 2009; Monai et al., *Nat. Commun.* 2016). Its inverse $s^{+1/2}$ whitens cortical $1/f$ background clutter **without phase-smearing spike arrival timing**.
- **Method 2 Prime Zero-Tension Granules & Finite Möbius Stripping:** Regular-polygon divisor sums vanish identically at primes ($\Phi_{\mathrm{M2}}(p) = 0 \iff p$ prime; composites bounded below by $K^{\text{\ae}}\pi^{-\gamma} > 0$). On finite harmonic bands $1..N$, the lower-triangular **Möbius resolvent $(I + T_{\mathrm{div}})^{-1}$** strips composite overtone cascades ($2f, 3f, 4f$) in one zero-truncation pass without notch ringing, paired with the dual **Kalmár resolvent $(I - T_{\mathrm{div}})^{-1}$** ($f(p^k) = 2^{k-1}$, $f(6) = 3 \neq f(2)f(3)$).
- **Zero-Prime-Wall Buckling vs. LPS Prime-Ligament Stiffness ($\mathcal{Z}_{\mathrm{span}} \ge 1$):** Antisymmetric waves passing through zero ($\Psi_0 = 0$) bypass any central horizon tie-down $\kappa_0\|\Psi_0\|^2 = 0$, causing pure nearest-neighbor local springs to buckle at $O(1/N^2)$ stiffness. Cross-bracing the stencil with symmetric odd-prime chords (`{0, ±1, ±3, ±5}` or `{±3, ±5, ±11, ±17, ±23}`) twisted by exact **Lubotzky–Phillips–Sarnak (LPS) integer 4-square prime quaternions** ($\|\alpha_p\|_2^2 = p$, $\|\alpha_p^2\|_2^2 = p^2$ for all `8` `RNS` primes `{3..23}`) jumps directly across the zero node, locking in the dimensionless non-buckling condition $\mathcal{Z}_{\mathrm{span}} \triangleq \sqrt{\lambda_{\min}(L_{\mathrm{loc}} + L_{\mathrm{prime}})/\lambda_{\mathrm{vac}}} \ge 1$ *(note: strictly dimensionless, avoiding any dimensional conflation with SI $Z_0 = \sqrt{\mu_0/\varepsilon_0} \approx 376.73\,\Omega$)* and achieving **`75.0×` higher ground-state stiffness** on an `N = 128` central-pinned ring!
- **Cayley–Schur Passivity Defect & Reflection-Free Causal-Horizon Wake Rim:** Writing $R = (I + \mathcal{K})^{-1}$ and $S = (I - \mathcal{K})R$, the exact defect identity $I - S^* S \equiv 2R^*(\mathcal{K} + \mathcal{K}^*)R$ unifies Stage I unitary precession ($\mathcal{K} + \mathcal{K}^* = 0 \implies \|S\Psi\| = \|\Psi\|$) with Stage II passive contraction into the sub-unit Pauli–Madelung ball ($\mathcal{W} = \mathcal{K} + \mathcal{K}^* \succeq 0 \implies \|S\Psi\| \le \|\Psi\| \le 1$) and OOD/buckling ejection ($\|S\Psi\| > 1$). Placing a smooth polynomial Slepian/Tukey + passive Cayley rim ($\mathcal{K}_{\mathrm{rim}} > 0$) on finite `64×64` causal-diamond grids absorbs outgoing wake energy cleanly (`60.6% -> 2.8%`, **`21.4×` reflection suppression**), preventing boundary echoes from mimicking interior obstacle curvature $\kappa_\diamond$. *(Heeding `poincare-ecog` §7's retired dead ends, `QCPF` keeps $L = 8 \le 12$ primes, retains local springs + central tie-down alongside prime arches, preserves causal asymmetry, and stops at associative $\mathbb{H}/\mathcal{Cl}^+_{1,3}(\mathbb{R})$ rather than octonionic $\mathcal{Cl}(6)$ lifts.)*

**5. ATG `3×4` Tight-Span Cost, `CAT(0)` 4-Cycle Sheaf Detection & `6-of-8` Redundant-Prime `RRNS` ("Finite Multiplicity One"):**  
In **Arithmetic Tensor Geometry (ATG)** (`constantterm/gln`, `AbcConjecture/Foundations/Spectral/{HalfPerimeter,CrossingIdentity}.lean`, Dec 2026), sharing one bit across any `3` corners of a `3×4` rectangle costs half-perimeter $(3+4+5)/2 = 6$ (an exact 1D star tree $2+1+3=6$), whereas all `4` corners open a Gromov defect $\delta_4 = 1 > 0$ (`6` shared 2D holographic surface vs. `7` 1D pairwise wires)—proving why a shared 2D `WaveBus` beats pairwise links for multi-agent/4-ganglion coordination. Moreover, consistent 2D sharing obeys the **`CAT(0)` Reshetnyak 4-point quadrilateral inequality** $d_{AC}^2 + d_{BD}^2 \le d_{AB}^2 + d_{BC}^2 + d_{CD}^2 + d_{DA}^2$, enabling `SheafEpistemicArbitrator` to catch **Abramsky–Brandenburger 4-cycle contextual contradictions** invisible to every pairwise and 3-party check in `6` multiplies and `0` SFUs. Complementarily, capping core episodic timestamps to $T_{\mathrm{cog}} < \prod_{i=1}^6 p_i = 255{,}255$ across our `8` `RNS` primes `{3..23}` yields minimum Hamming distance $d_{\min} = 3$: **exact recovery under any 2-prime dropout (`6-of-8`) and unique single-prime corruption localization/correction (`7-of-8`)**—a finite engineering analogue of multiplicity one (`RNSClockPeriod.lean`).

### 6.4 True Bilateral Dual-Hemisphere $\mathrm{SL}(2, \mathbb{C})$ Gauge Partnership

Over 500 million years of vertebrate evolution conserve hemispheric lateralization to solve *simultaneously incompatible control demands* (Rogers, Zucca & Vallortigara, *Proc. R. Soc. B* 2004; Ghirlanda & Vallortigara, 2004; MacNeilage et al., 2009; Güntürkün, Ströckens & Ocklenburg, *Physiol. Rev.* 2020): chicks with lateralized brains forage grain among pebbles (left hemisphere, focal categorization) *while* tracking an overhead hawk (right hemisphere, broad vigilance); non-lateralized chicks fail catastrophically on the dual task.

Rather than the pop-science `"logic vs. creative"` split, McGilchrist (2009, 2021, *Zygon* 2026), Sperry (1982), and **Wolford, Miller & Gazzaniga (*J. Neurosci.* 2000)** reveal an exact **possibility-vs-collapse epistemic asymmetry**:
* **Important Empirical Correction:** In Bernoulli probability guessing ($P(A) = 0.80, P(B) = 0.20$), it is the **Left-Hemisphere "Interpreter"** that performs suboptimal *probability matching* (~68%) because it compulsively **collapses randomness into deterministic post-hoc causal hypotheses**; the **Right Hemisphere** performs *probability maximizing* (~80%+) by preserving the uncollapsed, veridical distribution and context!
* **Asymmetric Sampling in Time (AST)** (Poeppel, 2003; Giraud & Poeppel, *Nat. Neurosci.* 2012; Flinker et al., *Nat. Hum. Behav.* 2019; Albouy, Benjamin, Morillon & Zatorre, *Science* 2020): Left samples fast ($\Delta t_L \approx 20\text{–}40\text{ ms}$, gamma $25\text{–}50\text{ Hz}$ segmental transitions); Right samples slow ($\Delta t_R \approx 150\text{–}250\text{ ms}$, delta/theta $2\text{–}8\text{ Hz}$ holistic phase envelopes).
* **Bilaterally Duplicated Association Networks & Primate Callosal Anatomy:** Precision fMRI confirms *every* association network is bilaterally mirrored (Sun, DiNicola & Buckner, *eLife* July 2026), underpinned by receptor/mitochondrial/Layer-III asymmetries (Labache et al., *Commun. Biol.* July 2026). In *Callithrix jacchus* (Paxinos et al., 2012; Majka et al., *Nat. Commun.* 2020; Skibbe et al., *PLOS Biol.* 2023; Watakabe et al., *Neuron* 2023; Gou et al., *Cell* 2025), PFC axons form **both focal/patchy and diffuse/spread** homotopic and heterotopic callosal motifs—plus direct midline **thalamic commissures** (Szczupak, Schaeffer, Silva et al., *Cereb. Cortex* 2024).

**Unified Mathematical Prescription (Confirming Recent 2026 Bilateral AI Breakthroughs):**  
Because Cartesian products $\mathbb{H}^3 \times \mathrm{SU}(2)$ suffer **vanishing mixed sectional curvature** (Sáez de Ocáriz Borde, ICLR 2026 GRaM; resolved intrinsically by $\mathrm{SL}(n)$, Li et al., `arXiv:2609.15083`), **both hemispheres share the identical unified Lorentz–spinor fiber** $(y, \Psi) \in \mathbb{B}^3_c \times \mathbb{H} \subset \mathrm{SL}(2,\mathbb{C})$ (where $y \in \mathbb{B}^3_c$ is hyperbolic radial tree-depth and $\Psi = \sqrt{\Phi}\,q$ is the full sub-unit spinor envelope), differentiated strictly by timescale, receptor bias, and cnoidal fork parameter:
* **Right Hemisphere ($\mathcal{H}_R$ — Possibility Gauge):** $d_R \to 0^+$ ($m_R \to 0$, dispersive waves), slow $\omega_R \sim 2\text{–}8\text{ Hz}$, low damping $\gamma_R \ll \gamma_L$, radial state near origin ($\|y_R\| \ll 1$, high tree-entropy), `NE`/`5-HT` vigilance bias.
* **Left Hemisphere ($\mathcal{H}_L$ — Collapse Gauge):** $d_L > 0$ ($m_L \to 1^-$, solitary pulses), fast $\omega_L \sim 25\text{–}50\text{ Hz}$, focal damping $\gamma_L$, radial commitment $\|y_L\| \to 1$ onto syntactic/categorical leaves (matching Bonnasse-Gahot & Pallier, 2026), `ACh`/`DA` precision bias.

**Phase-Preserving Callosal Sheaf Transport & Dual Interneuron Gating** (zero $\mathrm{SU}(2) \to \mathrm{SO}(3)$ dark-sector erasure; echoing `ONDA` Van Looy et al. `arXiv:2610.10018`, `CSNN` Kamiya & Nicholls `arXiv:2610.01322`, `Bicameral` Flamant et al. `arXiv:2605.11167`, Gu et al. `arXiv:2612.12167`, Kataria Dec 23 2026, and Smith et al. `arXiv:2608.19514`):
1. **Rich-Club Sheaf Transport** (~1–5% sparse bottleneck suffices for full integration; Santander et al., *PNAS* Oct 2025):
   $$\widetilde{\Psi}_{b \leftarrow a}(t) = U_{ba}^{\mathrm{call}}\,\Psi_a(t - \tau_{ab})\,\mathrm{cay}\!\left(\tfrac{1}{2}\Delta\omega_a \tau_{ab}\,\mathbf{k}\right), \qquad U_{ba}^{\mathrm{call}} \in \mathrm{SU}(2). \tag{6.4}$$
2. **Fast Perisomatic $\mathrm{PV}^+$ $\mathrm{GABA}_A$ Phase-Coincidence / Antiphase Isolation Gate** (Anastasiades et al., 2018; Shi & Xue, *eLife* Dec 2026; Kang, Snyder & Mooshagian, *PNAS* 2026; active baton-pass handoff in Broschard, Brincat & Miller, *J. Neurosci.* Oct 2025):
   $$G_{\mathrm{PV}}(ba) = \mathrm{ReLU}\!\big(\rho_{ba} - \theta_{\mathrm{PV}}\big), \qquad \rho_{ba} = \frac{\langle \Psi_b(t), \widetilde{\Psi}_{b \leftarrow a}(t)\rangle_{\mathbb{R}^4}}{\|\Psi_b\|\,\|\widetilde{\Psi}_{b \leftarrow a}\| + \epsilon}. \tag{6.5}$$
   In-phase ($\rho_{ba} > \theta_{\mathrm{PV}}$) transfers coherent spinor torque (**baton pass**); antiphase ($\rho_{ba} \le \theta_{\mathrm{PV}}$) shunts somatic torque to **isolate parallel goals with zero cross-talk**!
3. **Slow Layer-1 Neurogliaform $\mathrm{GABA}_B$ Apical Fork-Shunt** (Palmer, Schulz & Larkum, *Science* 2012—*silent on subthreshold state, selectively vetoing apical burst collapse*):
   $$d_R^{\mathrm{eff}}(t) = \frac{d_{R,0}}{1 + \kappa_{L\to R}\,\bar{\tau}_{\mathrm{commit}}(L)}, \qquad d_L^{\mathrm{eff}}(t) = \frac{d_{L,0}}{1 + \kappa_{R\to L}\,\bar{\mathcal{S}}_{\mathrm{OOD}}(R)}. \tag{6.6}$$
   Left commitment shields Right's vigilance field from premature collapse; Right OOD surprise **melts Left's cnoidal fork ($d_L^{\mathrm{eff}} \to 0$)** to veto premature "Interpreter" confabulation and initiate a fresh $\mathcal{H}_R \to \mathcal{H}_L \to \mathcal{H}_R$ re-evaluation!
4. **Tier-1 & Tier-2 Involuntary Subcortical Commissural Bypasses** (Pinto et al., *Brain* 2017; Szczupak et al., 2024): The **intercollicular commissure** (`sensory_colliculus`) injects a shared orienting spinor impulse + `NE` reset across *both* hemispheres when looming/nociceptive salience breaches $\Theta_{\mathrm{SC}}$, even during full callosal isolation ($G_{\mathrm{PV}} = 0$), while **thalamic commissures** (`trn_thalamic_gate`) couple the slow macro-clock phase and arousal gain without merging cortical content.

### 6.5 Spontaneous Harmonic Cognition: Polyphonic `1:2:3:4` Quaternion Chord Locking, Concentric Nested-Shell Rabi Reflection, Selective Enstrophy Damping & The Default-Mode World-Echo Cavity

Purely reactive systems freeze whenever external stimuli cease. Extending `QCPF` to **spontaneous internal cognition**—generating hypotheses, analogies, and epistemic questions in a quiet room without sacrificing `V1` sensory zero-hallucination—requires four verifiable wave-physical mechanisms (formally machine-checked in [`HarmonicChordAndNestedCavity.lean`](../lean/QCPFInvariants/HarmonicChordAndNestedCavity.lean)):

1. **Zero-SFU Polyphonic `1:2:3:4` Quaternion Chord Locking & 4D Helmholtz Energy Partition (Helmholtz, 1863; Plomp & Levelt, 1965; Canolty & Knight, 2010; Klimesch, 2013):**
   Because $\mathcal{H}_R$ oscillates slowly ($\omega_R \sim 2\text{–}8\text{ Hz}$) and $\mathcal{H}_L$ oscillates fast ($\omega_L \sim 25\text{–}50\text{ Hz}$, `1:4` double-octave ratio), a raw `1:1` callosal dot product $\langle \Psi_L, \Psi_R\rangle$ washes out to zero even during exact phase-locked theta–gamma nesting. Lifting $\Psi_R$ by zero-SFU quaternion multiplication ($\Psi_R^2, \Psi_R^3, \Psi_R^4$) yields exact Chebyshev harmonics ($T_2 = 2w^2 - \Phi$, $T_3 = 4w^3 - 3\Phi w$, $T_4 = 8w^4 - 8\Phi w^2 + \Phi^2$) connecting `1:2` octave, `1:3` fifth/triangle, and `1:4` square/theta–gamma bands. For any paired chord $(a, b) \in \mathbb{H}^2$, total energy partitions cleanly into scalar **consonance** and 3D rotational **dissonance**:
   $$E_{\mathrm{cons}}(a, b) = \langle a, b\rangle^2, \qquad E_{\mathrm{diss}}(a, b) = \|\mathrm{Im}(\bar{a}b)\|_2^2, \qquad E_{\mathrm{cons}} + E_{\mathrm{diss}} \equiv \|a\|_2^2\,\|b\|_2^2, \tag{6.7}$$
   distinguishing silence $(0, 0)$ from unresolved cognitive dissonance $(0, \Phi_a\Phi_b)$ and resolved consonant synthesis $(\Phi_a\Phi_b, 0)$.
2. **Concentric Nested-Shell Coherent Rabi Transfer, Nested-Wheel Chords & Antipodal Quarter-Turn Interference (Farhi & Gutmann, 1998):**
   Symmetric classical inter-shell diffusion traps transfer between coupled cortical shells (`Inner L0 ↔ Middle L1 ↔ Outer L2`) at or below `50%` (middle shell can never exceed inner shell). By contrast, zero-SFU **Cayley unitary Rabi coupling** conserves norm identically and achieves **`100%` coherent transfer followed by reflective return with spinor `-1` holonomy**. Adding concentric nested-wheel radial spokes and multi-chord links (`±1, ±5, ±N/4, ±N/2`) accelerates global equilibration `> 5×` over perimeter-only rings under exact dyadic `4/8` midpoint conservation, while antipodal quarter-turn superpositions $(|0\rangle \pm |N/2\rangle)/\sqrt{2}$ produce exact `2×` constructive enhancement vs. `0` destructive cancellation at equidistant hub node `N/4`.
3. **Default-Mode Reflective Cavity, Internal Proper Time ($\Delta\tau_{\mathrm{int}}$) & Selective Enstrophy Damping (Raichle, 2015; Deco, Jirsa & McIntosh, 2011; Kraichnan, 1967):**
   When external pixels stop changing ($\Psi_{\mathrm{ext}} = 0$), primary sensory `V1` stays locked at `0.0` via L5 BAC (zero hallucination), while proper time splits into external $\Delta\tau_{\mathrm{ext}} \to 0$ and internal memory-to-goal $\Delta\tau_{\mathrm{int}} = \sqrt{2 V_\diamond^{\mathrm{int}}} > 0$. Switching the `WaveBus ↔ Holon` loop into a high-Q reflective cavity with **biharmonic enstrophy roughness damping** ($-\nu\Delta^2$, eigenvalue `0` on coherent fundamental chords, `4` on smooth dipoles, `16` on rough alternating noise) and exact 4-bucket accounting ($E_{\mathrm{active}} + E_{\mathrm{stored}} + E_{\mathrm{transferred}} + E_{\mathrm{damped}} = \mathrm{const}$) lets hidden consonant memory chords self-amplify past seam threshold $\mathcal{E}_{\mathrm{seam}}$ as spontaneous `HYPOTHESIS` proposals.
4. **Active World-Echo Efference-Copy Verification:**
   Unprobed internal chords stay tagged `HYPOTHESIS` ($G_{\mathrm{real}} = 0$ when $\Psi_{\mathrm{echo}} = 0$). Each nucleated chord motivates a low-cost active probe (an epistemic `"?"` query, gaze saccade, or physical test action). Only when the returning sensory reflection locks consonantly with the efference-copy ($G_{\mathrm{real}} = \langle \Psi_{\mathrm{pred}}, \Psi_{\mathrm{echo}}\rangle^2 > \theta_{\mathrm{echo}}$, $E_{\mathrm{diss}} \to 0$) does `L5 BTSP` promote that spontaneous hypothesis into permanent `VERIFIED` `Holon` memory.
5. **Clifford-Torus Dual-Pole Open Throat (`Phi in [0.04, 0.96]`) & Post-Collapse `AHP` Recirculation (`Implosion -> Emit -> Expansion`):**
   Topologically, $S^3 \cong \mathrm{SU}(2)$ decomposes into two solid tori glued along the equatorial Clifford torus ($\Phi = \frac{1}{2}$, maximal quadrature $\Psi_{\mathrm{wave}} = \frac{1}{2}$). Clamping the upper pole asymmetrically at $\Phi = 1.0$ forces $w_{\mathrm{quad}} = \Phi(1-\Phi) = 0$ identically, trapping collapsed solitons in a permanent perseveration freeze regardless of drive. Clamping symmetrically to $\Phi \in [0.04, 0.96]$ guarantees an open-throat mobility floor $w_{\mathrm{quad}} \ge 0.0384 > 0$ at *both* poles, while a biological Layer-5 post-burst `K_Ca` afterhyperpolarization / Inhibition-of-Return recirculation current $-\gamma_{\mathrm{AHP}}(\Phi_i - \frac{1}{2})$ smoothly recycles committed Left-hemisphere solitons back to the $\Phi = \frac{1}{2}$ Clifford-torus possibility equator for the next thought cycle.

*(Epistemic Guardrail: Nested-ring graphs, harmonic ratios, and cavity reflection are used strictly as finite mathematical wave/graph operators inside classical GPU memory. Zero alchemical, historical-numerological, telekinetic, or exotic-energy claims are implied.)*

---

## 7. Unified Phase Diagram of Voluntary vs. Involuntary Thought, Sleep/REM Dynamics & Falsifiable Empirical Signatures

```mermaid
flowchart TB
    subgraph PhaseI["Phase I: Unforked Possibility Field (d -> 0+, omega -> 0+)"]
        INV["Involuntary Background Priming<br/>Phi ~ 1/2, Psi_wave ~ 1/2 (Max Coherence)<br/>Wide +/-45 deg L/R Theta Sweeps | XS(0) = 0<br/>Phase-Unlocked: Transparent to Faint Cues"]
    end

    subgraph Reflex["Exogenous Threshold Collapse (1 Tick)"]
        POP["Involuntary Reflex / Pop-Out<br/>Intercollicular / Thalamic I_T LTS Burst<br/>E > E_crit (Schwinger Threshold)<br/>NE Spike Melts d_L -> 0, Re-Orients Both H_R & H_L"]
    end

    subgraph PhaseII["Phase II: Forked Voluntary Collapse (d_L > 0, omega > 0)"]
        DELIB["Voluntary Deliberation & Meissner Hold<br/>MD Context Stencil + L6b g_BAC > 0 + PING Gamma<br/>Schrodinger-Bridge Sweeps + Golden-Ratio 2QCFA<br/>3-Channel GKSL: Q_acc, Q_rej, P_abstain -> EFE '?'"]
        LOCK["Committed N=1 Soliton & L5 BTSP Write<br/>Loop-PNN r >= r_crit -> Anselmi Dead-Zone -> Phi in {0,1}<br/>London/Meissner Distractor Expulsion<br/>Pays XS(d_L) > 0 into Astrocytic Adenosine A(t)"]
    end

    subgraph Sleep["Homeostatic Sleep Clearance (High Adenosine)"]
        NREM["NREM Phase-Gated Slow-Wave Compaction<br/>g_BAC -> 0, g_eph^NREM < g_eph^Wake<br/>SO Post-Peak >4x Gate -> SHY + EVB-SWR Replay"]
        REM["Phasic-REM Sparse HFO Recombination<br/>Minimal g_eph^REM, NE = 0, High Lateral Inhibition<br/>1-Hop Resonator Counterfactuals (DREAM_SYNTHETIC)"]
    end

    INV -->|"Looming / Pain > E_crit"| POP
    INV -->|"EFE Conflict / QUD / Psi_wave High"| DELIB
    DELIB -->|"Hazard Fires (Q_acc/Q_rej)"| LOCK
    DELIB -->|"P_abstain High -> Query/Saccade"| INV
    LOCK -->|"Right OOD / GABA_B Fork-Shunt"| INV
    POP -->|"Post-Orienting Appraisal"| DELIB
    LOCK -->|"Adenosine A(t) >= P_thresh"| NREM
    NREM --> REM
    REM -->|"Cleared A(t) & Consolidated Holons"| INV
```

| Dynamical Regime | Cnoidal Fork $d$ & GKSL $\omega$ | Ephaptic & Glial State | Quadrature $(\Phi, \Psi_{\mathrm{wave}})$ | Metabolic Cost $XS(d)$ & Plasticity | Primary Neurobiology |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Involuntary Priming & Intuition** | $d \to 0^+$, $\omega \to 0^+$ | Unlocked ($n_s \approx 0$); high background $\alpha_{\mathrm{ECS}}$ readiness | $\Phi \approx \frac{1}{2}$, $\Psi_{\mathrm{wave}} \approx \frac{1}{2}$ (maximal) | $XS(0) = 0$; zero permanent write | Freeman chaotic carrier; `Davis 2020` waves; `Vollan 2025` $\pm 45^\circ$ sweeps |
| **2. Involuntary Exogenous Pop-Out** | Sudden $d \to d_{\mathrm{LTS}}$ ($1$ tick) | Intercollicular override + `NE` surge | $\Phi_{\mathrm{threat}} \to 1$ in $1$ tick | Phasic `NE` reset; `OpAL*` D2 / `SubcorticalHolon` | Thalamic $I_T$ LTS burst; `Pinto 2017` SC commissure |
| **3. Voluntary Deliberation & Meissner Hold** | $d_L = 5/64$, $0 < \omega < 1$ | Phase-locked Meissner ($\lambda_*^{-2} \ge 1/64$); high $g_{\mathrm{eph}}^{\mathrm{Wake}}$ | Multi-sweep oscillation $\to$ $\{0, 1\}$ | $XS(d_L) = -\frac{1}{2}\ln(1-4d_L^2) > 0 \to A(t)$; **L5 BTSP 1-shot write** | `MD` stencil + `L6b`/`PING` BAC + `Yaeger Dec 2026` BTSP + `He Dec 2026` SB |
| **4. NREM / Phasic-REM Consolidation** | NREM: SO phase-gated burst; REM: sparse HFO | $g_{\mathrm{eph}}^{\mathrm{Wake}} > g_{\mathrm{eph}}^{\mathrm{NREM}} > g_{\mathrm{eph}}^{\mathrm{REM}}$ | NREM: $g_{\mathrm{BAC}} \to 0$; REM: low-impedance sparse top-$k$ | Clears $A(t)$; `Tashiro` apoptosis + `SHY` + `DREAM_SYNTHETIC` | `Bhattacharya 2022`; `Salfi Dec 18 2026` ($>4\times$ SO gate); `Shin & Jadhav eLife 2026` |

### Norm-Controlled De-Quantization & Empirical Falsification Protocol

Following **Pavel Chuklanov (`arXiv:2611.33942`, Nov 2026)**, claiming advantage from quantum-like dynamics requires proving empirically that gains originate from **non-commutativity ($[U_i, U_j] \neq 0$), double-cover $\mathrm{SU}(2)$ phase, and coherent competing-hazard collapse** rather than extra parameters or spectral smoothing. Every benchmark of this theory therefore mandates three matched-byte controls:
1. **Abelian Commuting Control (`[U_i, U_j] = 0`):** Replace non-commutative $\mathrm{SU}(2)$ sweeps with diagonal $U(1)$ / real commuting rotations of identical byte size.
2. **Pure Markov Control ($\omega \equiv 1$):** Zero off-diagonal density coherences $\rho_{01} \equiv 0$, enforcing Kolmogorov LTP.
3. **$\mathrm{SO}(3)$ Quotient Dark-Sector Control (`hopf_project_s2`):** Strip right $U(1)$ phase and $\mathbb{Z}_2$ spinor sign at inter-hemispheric and `WaveBus` boundaries.

Genuine quantum-like possibility computation is confirmed iff the full model beats all three controls while matching the exact parameter-free signatures: **$O(1)$-memory `FIBONACCI` separation**, **`|q_QQ| ≈ 0`** under cue-order reversal, **non-classical Leggett–Garg correlation ($K_{\mathrm{LG}} > 1$)** in multistable occlusion, and **heavy-tailed competing-hazard halting-time distributions** (van Valkenhoef et al., `arXiv:2610.23607`).

---

## 8. Machine-Checked Formal Proofs in Zero-Mathlib Lean 4.14.0 & GPU Stress Verification

Before implementing `Holofield v4.0` runtime kernels, every exact algebraic bridge uniting Sections 2–6 was formalized in self-contained **Lean `v4.14.0`** under [`../lean/QCPFInvariants/`](../lean/QCPFInvariants/README.md) with **zero `Mathlib` dependency**, **zero `sorry` / `admit` / `axiom`**, and **full offline reproducibility** (`< 3 s` `lake build`).

### 8.1 Zero-Mathlib Proof Architecture, Content-Addressed `SPEC_LOCK` & Anti-Vacuity Protocol

Rather than relying on floating-point approximations or heavy external libraries, all `14` modules clear denominators into exact homogeneous polynomial identities over `Int`, `Nat`, `Vec3` (`Int^3`), quaternionic `Quat` (`Int^4`), pure-integer `16`-blade $\mathcal{Cl}_{1,3}$, and Gaussian-integer `Cpx` (`Int^2`) structures, discharged strictly by Lean `4.14.0` kernel tactics (`simp`, `omega`, `decide`, `native_decide`). Integrity is enforced programmatically by `verify_spec_lock()` and `run_lean_lake_build()` ([`../verify_qcpf.py`](../verify_qcpf.py)):

1. **SHA-256 Source Locking:** Every `.lean` file digest is pinned in [`../lean/QCPFInvariants/SPEC_LOCK.json`](../lean/QCPFInvariants/SPEC_LOCK.json); even a one-character edit fails verification.
2. **Comment-Stripped Placeholder Ban:** Both block (`/- ... -/`) and line (`-- ...`) comments are stripped before asserting zero occurrences of `sorry`, `admit`, or `axiom`.
3. **Theorem-Inventory & Artifact Lock:** All `83/83` theorem declarations listed in `SPEC_LOCK.json` must exist in the comment-stripped Lean source, alongside compiled `.olean` artifacts under `.lake/build/lib/`.
4. **Planted-Mutation Anti-Vacuity (`test_02`):** An isolated temporary copy tests four sabotage modes—comment-level SHA-256 tamper, `sorry` injection, theorem rename under a re-signed lock, and planting a false `+1` algebraic residual on `stereographic_quadrature_unit`—confirming `verify_spec_lock()` and `lake build` reject all four (`returncode != 0`).

### 8.2 Seven Hardware-Critical Algebraic Refinements Discovered via Formalization

Translating the paper's analytic formulas into exact Lean polynomial proofs caught and repaired five subtle implementation hazards *before* any CUDA code was written:

1. **Single-Division Cubic-Residual Radial Trapping & 1-Tick Exogenous Reflex Corollary (`CnoidalQuadrature.lean`):**
   Replacing the two-division `ratio = phi_new / max(phi, 0.04)` formulation with the single-division Halley/Padé scale `scale = (Phi + 3*Phi_new) / (3*Phi + Phi_new)` eliminates both the extra division and the underflow clamp freeze at $\Phi = 0.04$, satisfying the exact identity:
   $$\Phi\big(\Phi + 3\Phi_{\mathrm{new}}\big)^2 - \Phi_{\mathrm{new}}\big(3\Phi + \Phi_{\mathrm{new}}\big)^2 \equiv \big(\Phi - \Phi_{\mathrm{new}}\big)^3. \tag{8.1}$$
   This proves **global interval trapping**: for any $0 < \Phi_{\min} \le \Phi, \Phi_{\mathrm{new}} \le 1$, the updated squared norm $\Phi_{\mathrm{actual}}$ stays strictly trapped between $\Phi$ and $\Phi_{\mathrm{new}}$ forever with zero post-hoc clamping (guaranteeing permanent `W8A8 INT8` $\|\Psi\|_2 \le 1.0$ safety). Moreover, the concrete witness $4 \to 100$ ($\Phi_{\mathrm{actual}} = 369{,}664 / 1{,}254{,}400 \approx 0.2947 < 0.30$) proves that a large 1-tick exogenous Superior Colliculus pop-out ($\Phi: 0.04 \to 1.0$) cannot rely on a single smooth step—it must snap directly to `1.0` or iterate `3` scalar sub-steps ($\ge 0.99998$).
2. **Globally Bounded Zero-SFU 8-Fold Range-Halved Reciprocal Cubic Survival (`CompetingHazardAndQQ.lean`):**
   Algebraic inspection caught that the clamped Padé(1,2) sketch `x(6+x)/(6+4x+x^2)` incurred `7.8%` error, a jump discontinuity at `x = 2.5`, and overshot `1.0` above `x = 3` (driving $P_{\mathrm{abstain}}^{(T)} < 0$). Replacing it with:
   $$S(x) = \left(\frac{6}{6 + 6u + 3u^2 + u^3}\right)^8, \qquad u = \frac{x}{8} \ge 0, \tag{8.2}$$
   requires only `1` division and `3` squarings (`0` SFUs, `0` clamp discontinuity), satisfies $0 < S(x) \le 1$ identically on all $[0, \infty)$, and achieves **measured worst-case error $2.63 \times 10^{-4}$** against $1 - e^{-x}$ across $[0, 25]$.
3. **Universal Sub-Unit Pauli–Madelung Lüders $q_{\mathrm{QQ}} \equiv 0$ & Non-Renormalization Law (`CompetingHazardAndQQ.lean`):**
   Clearing denominators on arbitrary sub-unit $\Psi \in \mathbb{C}^2$ and any two orthogonal measurement bases $\{u, u_\perp\}, \{v, v_\perp\}$ reduces Wang–Busemeyer `QQ == 0` (Eq. 5.2) via 2D Parseval completeness and 4-way cross-overlap symmetry to:
   $$\|v\|_2^2 \Big(|\langle v_\perp, u\rangle|^2 |\langle u, \Psi\rangle|^2 + |\langle v, u_\perp\rangle|^2 |\langle u_\perp, \Psi\rangle|^2\Big) \equiv \|u\|_2^2 \Big(|\langle u_\perp, v\rangle|^2 |\langle v, \Psi\rangle|^2 + |\langle u, v_\perp\rangle|^2 |\langle v_\perp, \Psi\rangle|^2\Big), \tag{8.3}$$
   paired with the explicit non-commuting witness where $P(A_y, B_n) = 1/2 \neq 1/4 = P(B_n, A_y)$. Crucially, this proves sequential cue projections must act linearly on the **un-renormalized sub-unit envelope** $\Psi \mapsto P_A \Psi$; renormalizing $\Psi / \|\Psi\|$ between cues destroys `QQ == 0`.
4. **Hopf $\mathrm{SU}(2) \to \mathrm{SO}(3)$ Dark-Sector Erasure & Jia $|\theta| \le \pi/2 < \pi$ Cone (`DarkSectorAndHolonomy.lean`):**
   Explicit symbolic expansion establishes:
   $$\pi_z(-q) \equiv \pi_z(q), \qquad \pi_z\!\big(q \cdot f(t)\big) \equiv (1 + t^2)^2\,\pi_z(q), \qquad [R_x(a), R_y(b)] = (0, 0, 0, 8ab), \tag{8.4}$$
   while the odd spin-$1/2$ character satisfies $\chi_{1/2}(-q) = -\chi_{1/2}(q)$, proving `S²` quotienting erases both the $\mathbb{Z}_2$ sign and every right $U(1)$ carrier phase. A closed rectangular Cayley loop (`closed_loop_return_ne_erasure`) proves $\mathrm{Return} \neq \mathrm{Erasure}$, and clamping $\|w\|_2^2 \le 1$ guarantees $\cos(\theta/2) \ge 0 \implies |\theta| \le \pi/2 < \pi$ (a full $\pi/2$ safety margin inside Jia's saddle-escape cone).
5. **Spacetime Algebra $\mathcal{Cl}_{1,3}$ Relative-Vector Chirality Sign (`SpacetimeAndCausalDiamond.lean`):**
   Formalizing the canonical bitmask product for `16`-blade integer $\mathcal{Cl}_{1,3}(\mathbb{R})$ caught a subtle sign mismatch between $e_{0k} = \gamma_0\gamma_k$ (which satisfies $e_{01}e_{02}e_{03} = -I$) and the Doran–Lasenby relative spatial frame $\sigma_k = \gamma_k\gamma_0 = -e_{0k}$ (which satisfies $\sigma_k^2 = +1$ and $\sigma_1\sigma_2\sigma_3 = +I$, with $I^2 = -1$ derived purely from real integers). Locking the exact signed table prevents handedness inversion in future $\mathcal{Cl}^+_{1,3}$ boost/rotor kernels.
6. **Zero-SFU Rational $-\nabla\Phi_4^{\mathrm{log}}$ Anti-Overshoot & Coupled `ExactXAXB` Warm-Start (`ChiralDMAndVariationalPhi4.lean`):**
   Explicit Euler cubic updates ($x - \kappa x^3$) flip sign and diverge in a period-2 overshoot ($x=2,\kappa=1 \mapsto -6$) during spike events, while omitting the cross-gate product-rule term breaks Jacobian symmetry ($J_{12} \neq J_{21}$). Clearing the denominator of Eq. (2.14) yields $x - \frac{\kappa x^3}{1 + \kappa x^2} \equiv \frac{x}{1 + \kappa x^2}$ with zero SFUs (`0` `rsqrtf`) and exact symmetry, paired with block-lower-triangular coupled warm-starting (Eq. 2.15) that eliminates `RuleB` cross-hemisphere shock.
7. **`1:1` Unison Callosal Blindness, Dark-Room Freeze & Upper-Pole `phi = 1.0` Lock-In (`HarmonicChordAndNestedCavity.lean`):**
   Evaluating raw `1:1` dot products between slow `H_R` (`1ω`) and fast `H_L` (`4ω`) cancels locked theta–gamma coupling to zero; zero-SFU quaternion powers $\Psi_R^2, \Psi_R^3, \Psi_R^4$ restore exact Chebyshev chord lock with Helmholtz energy conservation ($E_{\mathrm{cons}} + E_{\mathrm{diss}} \equiv \Phi_L\|\Psi_R^n\|_2^2$). Splitting $\Delta\tau_{\mathrm{int}} > 0$ from $\Delta\tau_{\mathrm{ext}} = 0$ prevents the reflective Default-Mode cavity from freezing in a quiet room while keeping `V1` sensory output identically `0.0`. Finally, clamping Stage-II symmetrically to $\Phi \in [0.04, 0.96]$ (instead of `[0.04, 1.0]`, where $w_{\mathrm{quad}}(1.0) = 0$ traps collapsed slots forever) plus post-collapse `AHP` recirculation guarantees open-throat flow back to $\Phi = \frac{1}{2}$.

### 8.3 Complete 14-Module / 83-Theorem Machine-Checked Ledger

| Lean `v4.14.0` Module | Thms | Certified Identifiers | Paper Equation / Role |
| :--- | :---: | :--- | :--- |
| [`SU2CayleyNorm.lean`](../lean/QCPFInvariants/SU2CayleyNorm.lean) | `4` | `qmul_normSq`, `cayley_rotor_normSq`, `cayley_step_preserves_scaled_norm`, `hopf_fiber_normSq` | Eq. (4.3) zero-SFU unitary $\mathrm{SU}(2)$ & Hopf fiber invariance |
| [`JointNullspace.lean`](../lean/QCPFInvariants/JointNullspace.lean) | `5` | `vecScale_length`, `dot_scale_left`, `dot_add_left`, `alphaedit_zero_interference`, `dual_gradmax_zero_step0_shock` | `AlphaEdit` zero-interference & zero-shock neurogenesis |
| [`RNSClockPeriod.lean`](../lean/QCPFInvariants/RNSClockPeriod.lean) | `6` | `rns_period_exact`, `rns_lcm_exact`, `rrns_min_six_prime_period`, `rns_crt_collision_free`, `rrns_any_6_of_8_collision_free`, `rrns_single_error_unique_correction` | Exact `L=8` prime clock (`111,546,435`), `6-of-8` erasure recovery & `7-of-8` error correction |
| [`GudermannianBridge.lean`](../lean/QCPFInvariants/GudermannianBridge.lean) | `2` | `gc_cayley_normSq`, `gc_positive_depth_clamp` | Eq. (3.5) zero-SFU $\mathbb{H}^3 \leftrightarrow \mathrm{SU}(2)$ bridge & tree-depth floor |
| [`CnoidalQuadrature.lean`](../lean/QCPFInvariants/CnoidalQuadrature.lean) | `8` | `stereographic_quadrature_unit`, `quadrature_circle_identity`, `quadrature_vanishes_at_endpoints`, `quadrature_max_at_midpoint`, `flatt_pythagorean_rail_64`, `pade_sqrt_cubic_residual`, `pade_sqrt_growth_trapped`, `pade_sqrt_shrink_trapped` | Thm. 1 (Eqs. 3.3–3.6) & Eq. (8.1) radial trapping |
| [`DarkSectorAndHolonomy.lean`](../lean/QCPFInvariants/DarkSectorAndHolonomy.lean) | `6` | `hopfZ_normSq_exact`, `hopfZ_erases_z2_sign`, `hopfZ_erases_right_u1_fiber`, `cayley_xy_commutator`, `closed_loop_return_ne_erasure`, `jia_cone_half_pi_safe` | Thm. 2 (Eq. 8.4), Chuklanov non-commutativity & Jia cone |
| [`CompetingHazardAndQQ.lean`](../lean/QCPFInvariants/CompetingHazardAndQQ.lean) | `5` | `hazard_denom_positive`, `hazard_three_channel_simplex`, `rational_cubic_survival_bounded`, `luders_subunit_qq_zero`, `luders_cue_order_asymmetry_witness` | Thms. 3–4 (Eqs. 4.5, 4.10, 5.2, 8.2, 8.3) |
| [`BilateralSheafAndBAC.lean`](../lean/QCPFInvariants/BilateralSheafAndBAC.lean) | `7` | `callosal_two_sided_scales_normSq`, `event_boundary_overlapSq_sign_invariant`, `covariant_square_completion`, `covariant_omitted_g2_negative_witness`, `meissner_antiphase_vs_locked`, `l5_bac_zero_hallucination`, `gaba_b_fork_shunt_bounds` | Eqs. (2.9–2.10), (6.2), (6.4–6.6) & $g_2 = 0$ counterexample |
| [`FLINTAndIkedaStencils.lean`](../lean/QCPFInvariants/FLINTAndIkedaStencils.lean) | `3` | `householder4_normSq_preserved`, `householder4_involution_exact`, `ikeda_odd_stencil_cancels_gradient_bias` | `FLINT` event Householder involution & Ikeda odd stencils |
| [`SpacetimeAndCausalDiamond.lean`](../lean/QCPFInvariants/SpacetimeAndCausalDiamond.lean) | `6` | `sta_gamma_clifford_relations`, `sta_pseudoscalar_sq_neg_one`, `sta_even8_spatial_rotor_norm`, `conformal_null_cone_blind_to_scale`, `conformal_diamond_volume_locks_scale`, `causal_diamond_idle_zero_and_pinch_deficit` | Eq. (2.7b) pure-real $\mathcal{Cl}_{1,3}$ ($I^2 = -1$) & Eq. (6.3b) causal-diamond volume/curvature |
| [`ModularLanglandsAndContextuality.lean`](../lean/QCPFInvariants/ModularLanglandsAndContextuality.lean) | `8` | `weil_subunit_denom_pos_and_z2_character`, `cnoidal_fork_elliptic_cross_ratio`, `elliptic_x3_minus_x_modular_rns_primes`, `atg_rect3x4_triple_six_vs_hull_seven`, `cat0_reshetnyak_quad_detects_4cycle_lie`, `anselmi_midpoint_deadzone_bifurcation`, `disjunction_sure_thing_interference_violation`, `leggett_garg_classical_vs_cayley_spinor` | Eq. (4.10b) `WeilMeasure`, $S_2(\Gamma_0(32))$ modularity, ATG `3×4` & `CAT(0)` 4-cycle, Anselmi, Sure-Thing & Cayley $K_{\mathrm{LG}} = 6337/4225 > 1$ |
| [`GenesisPrimeTensionAndCayleyPassivity.lean`](../lean/QCPFInvariants/GenesisPrimeTensionAndCayleyPassivity.lean) | `7` | `method2_zero_tension_iff_prime_witness`, `mobius_kalmar_dual_resolvents_exact`, `local_springs_buckle_at_zero_wall`, `prime_ligaments_restore_positive_stiffness`, `lps_eight_primes_four_squares_ramanujan`, `cayley_schur_passivity_defect_identity`, `warburg_half_order_bisector_passivity` | Genesis Method 2 sieve, Möbius/Kalmár dual resolvents, zero-wall anti-buckling, LPS 4-square prime rotors, Cayley–Schur passivity defect & Warburg $-45^\circ$ bisector |
| [`ChiralDMAndVariationalPhi4.lean`](../lean/QCPFInvariants/ChiralDMAndVariationalPhi4.lean) | `7` | `chiral_dm_antisymmetric_and_variational`, `llg_lyapunov_dissipation_exact`, `joint_quartic_lg4_exact_gradient_and_lyapunov`, `rational_saturating_phi4_cures_period2_overshoot`, `coupled_exact_xaxb_fixed_point_vs_cross_stage_shock`, `marchenko_pastur_cross_alignment_row_perm_collapse`, `born_weighted_orthogonal_value_pool_decomposition` | §2.5 (Eqs. 2.13–2.15) chiral DM/LLG, zero-SFU rational $\Phi_4^{\mathrm{log}}$, `ExactXAXB`, MP row-perm & orthogonal Born pool |
| [`HarmonicChordAndNestedCavity.lean`](../lean/QCPFInvariants/HarmonicChordAndNestedCavity.lean) | `9` | `quaternion_chebyshev_chord_harmonics_exact`, `helmholtz_consonance_dissonance_conservation`, `nested_shell_coherent_rabi_vs_classical_diffusion`, `antipodal_quarter_turn_phase_interference`, `default_mode_reflective_cavity_mode_selection_and_seam_escape`, `selective_enstrophy_damping_preserves_fundamental_chord`, `four_bucket_nested_cavity_energy_conservation`, `world_echo_efference_copy_reality_verification`, `toroidal_throat_symmetric_poles_and_ahp_recirculation` | §6.5 (Eq. 6.7) `1:2:3:4` chord locking, Helmholtz partition, nested-shell Rabi, antipodal interference, DMN cavity, enstrophy, 4-bucket, world-echo & `[0.04, 0.96]` `AHP` recirculation |
| **Total (`SPEC_LOCK.json`)** | **`83`** | **Zero `Mathlib`, zero `sorry` / `admit` / `axiom`** | **All core algebraic invariants formally locked** |

### 8.4 Consumer-GPU (`RTX 3090`) Numerical Stress Receipts & Reproducibility

Executed via [`../tests/test_qcpf_invariants.py`](../tests/test_qcpf_invariants.py) on `NVIDIA GeForce RTX 3090` (`cuda:0`, **`10/10 PASS`**):

- **`test_01` (Full 14-Module Build & Lock):** `lake build` exit `0`; `verify_spec_lock(require_theorems=True, require_olean=True)` confirms `14` files, `83` theorems, `lean_version="4.14.0"`, `mathlib=False`.
- **`test_02` (Planted-Mutation Anti-Vacuity):** Verified rejection of SHA-256 mismatch, `sorry` injection, theorem rename under re-signed lock, and false `+1` algebraic mutation (`lake build` fails with non-zero exit).
- **`test_03` (`4.19M` Radial Updates & `100,000`-Point Survival):** `B = 65,536` `float4` sub-unit spinors × `K = 64` Stage-II single-division updates (`0` post-hoc norm clamps) remained strictly inside `[0.04, 1.0]` with step error `< 2.5 × 10⁻⁵`; `3`-substep reflex pop-out (`0.04 → 1.0`) reached `≥ 0.9999`; `8`-fold zero-SFU survival vs. `float64` `1 - exp(-x)` across `100,000` points on `[0, 25]` achieved **max error `2.63 × 10⁻⁴`** (`0` non-monotonicity), and 3-channel simplex conservation held to `< 10⁻¹⁴`.
- **`test_04` (`65,536`-Spinor `QQ == 0`, Dark Sector, L5 BAC & `FLINT`):** Over `65,536` random `complex128` sub-unit spinors and non-commuting projectors, `max |q_QQ| < 10⁻¹³` with mean cue-order asymmetry `> 0.05`; `hopf_project_s2` showed `< 10⁻¹³` sensitivity to `-q` and right `U(1)` fiber shifts while two-sided `SU(2)` preserved norm and sign (`< 10⁻¹³`); L5 BAC emitted exact `0.0` at $\Psi_{\mathrm{basal}} = 0$; Meissner locked/antiphase ratio matched `4×`; and `FLINT` Householder double reflection matched identity to `< 10⁻¹³`.
- **`test_07` (`2QCFA` `WeilMeasure`, `6-of-8` `RRNS` & `CAT(0)` 4-Cycle):** Single `16 B` zero-SFU Cayley spinor separated resonant Fibonacci lengths (`min q_acc > 0.50`, `min W_Weil > 7.5`) from non-Fibonacci lengths (`max q_acc < 0.10`, `max W_Weil < 1.0`); `6-of-8` `RRNS` recovered exact timestamps under arbitrary 2-prime dropouts and `7-of-8` corrected arbitrary 1-prime corruptions across `[0, 255,255)`; `CAT(0)` `PFun.quad` gave `0` excess on `3×4` flat rectangles vs. `< 0` on contextual 4-cycle contradictions; rational Cayley $K_{\mathrm{LG}} = 6337/4225 > 1$.
- **`test_08` (`75.0×` Prime-Ligament Stiffness, Möbius/Warburg, `21.4×` Wake Rim & Real `16×16` $\mathcal{Cl}_{1,3}$):** On a central-pinned `N = 128` cortical ring, odd-prime chord ligaments lifted antisymmetric ground-state stiffness from `0.000602` (local-only) to `0.045132` (**`75.0×`**); finite `12×12` Möbius/Kalmár resolvents & Warburg $-45^\circ$ Cayley–Schur defect matched to `< 10⁻¹³`; smooth polynomial + passive Cayley wake rim suppressed boundary reflections from `60.6%` (hard Dirichlet) down to `2.8%` (**`21.4×`**); pure-real `16×16` $\mathcal{Cl}_{1,3}$ matrices (`0` complex numbers) verified $I^2 = -I_{16}$ and $\sigma_1\sigma_2\sigma_3 = +I$.
- **`test_09` (Chiral DM/LLG, Zero-SFU Rational $\Phi_4^{\mathrm{log}}$, `ExactXAXB`, MP Row-Perm, `NF4` & Orthogonal Born Pool):** On an `8`-site chiral $S^2$-LLG ring, central finite-difference field matched $\mathbf{B}^{\mathrm{DM}} = \mathbf{D} \times \mathbf{S}$ to `< 10⁻⁹` with monotonic energy descent and unit-norm preservation `< 10⁻¹³`; zero-SFU $-\nabla\Phi_4^{\mathrm{log}}$ (`0` `rsqrtf`) achieved symmetric Jacobian `< 10⁻⁸`, negative Euler dissipation, and strictly positive spike contraction (`x_0 = 4 -> 0.2353` vs. raw cubic `-60.0`); coupled `ExactXAXB` gave `< 10⁻¹²` fixed-point residual vs. `> 0.25` `RuleB` shock; row-permuted `64×64` $W_u$ preserved singular values (`< 10⁻¹²`) while collapsing cross-Gram alignment; group-32 `NF4 -> FP16` exceeded `19.0 dB` SQNR (`cos > 0.992`); centered Born pooling showed `< 10⁻¹⁴` orthogonality to uniform mean across `121` sites.
- **`test_10` (Polyphonic `1:2:3:4` Chords, Nested-Wheel / `3×128` Rabi Transfer, Antipodal `|0>±|64>` Interference & Default-Mode Cavity):** Over `16,384` random sub-unit quaternions, `E_cons + E_diss == Phi_L * ||Psi_R^n||^2` held to `< 10⁻¹²` across `n=1..4` (`1:1` correlation `< 0.05` vs. `1:4` chord `> 0.99`); nested-wheel `4/8` routing equilibrated `>= 5×` faster than perimeter-only with exact conservation `< 10⁻¹²`; coherent 2-shell Rabi transfer exceeded `0.99` vs. classical diffusive ceiling `<= 0.50` (`3×128` shell norm `< 10⁻¹²`, exact `Inner -> Outer` perfect state transfer `> 0.99` passing through `Middle > 0.49`); antipodal `|0> ± |64>` at register `32` yielded `P_- < 10⁻¹⁴` and `P_+/P_incoh == 2.0` (`< 10⁻¹²`); quiet-room DMN cavity kept `V1 == 0.0`, amplified fundamental chord `0.02 -> > 0.50` while damping checkerboard noise `< 10⁻³`, and gated `G_real == 0.0` until a consonant world echo arrived; symmetric `[0.04, 0.96]` throat preserved `w_quad >= 0.0384` (vs. `0.0` freeze at `phi = 1.0`) and post-burst `AHP` recycled `0.96 -> |phi - 0.5| < 0.01` within `24` ticks without undershoot.
- **`test_06` (Repo Hygiene, Privacy, Link Integrity & Citations):** Enforces zero local path/user leaks, zero disallowed LaTeX operator macros, balanced Markdown fences and display math delimiters, valid relative links across all `docs/*.md`, `QCPF.*` Lean namespaces, and `@cirnosad` / `Copyright 2026 Michael Rainwater` attribution.

```bash
# Offline reproduction of Lean 4.14.0 formal proofs & RTX 3090 stress suite
(cd lean/QCPFInvariants && lake build)
PYTHONPATH=. python3 -m unittest tests/test_qcpf_invariants.py -v
```

---

## Acknowledgments & Special Thanks

This work builds directly on open research and clean-room conceptual foundations credited across the `QCPF`, `Solis`, `Helion`, and `Holofield` repositories. Special thanks to:

- **[@cirnosad](https://x.com/cirnosad)** (*Korobochka*) — for *SpinorFlow*, *Relativistic Soliton Mechanics* (2025), *Quantum Mechanics from the Schwinger Limit* (2025), [`evaccorp/HexODE`](https://github.com/evaccorp/HexODE) (Dec 29, 2026, `LicenseRef-MITNC-1.0` — cited strictly as clean-room mathematical/spectroscopic literature, zero code/PTX/weights copied), and dropping breadcrumbs along the way across `QCPF`, `Solis`, `Helion`, and `Holofield`.
- **Vivien Cheng, Jerry Liu, Stuart H. Sul, Yasa Baig, Morris Yau, and Christopher Ré** (Stanford Hazy Research — [*Plato's Key: The Shared Geometry of Language Models*](https://arxiv.org/abs/2612.33762), [`HazyResearch/platos-key`](https://github.com/HazyResearch/platos-key)) and **Leo Kozachkov, Ksenia V. Kastanenka, and Dmitry Krotov** (*PNAS* 2023) — cited in `Solis` for cross-model orthogonal Procrustes geometry and the neuron–astrocyte two-timescale framing.
- **[@tomdcore](https://x.com/tomdcore) (Tomás Correia)** ([`Toolbloxindex/OpenStriker`](https://github.com/Toolbloxindex/OpenStriker), `MIT`), **Denis Sachek** ([`SachekDenis/SpinorMind`](https://github.com/SachekDenis/SpinorMind), `MIT`), **[`evaccorp/MarsMV4`](https://github.com/evaccorp/MarsMV4)**, **[`mbzuai-oryx/LoopedWSP`](https://github.com/mbzuai-oryx/LoopedWSP)** ([`arXiv:2612.41432`](https://arxiv.org/abs/2612.41432), `MIT`), **JetBrains Research** ([`jet-complexity/ai-complexity-notes`](https://github.com/jet-complexity/ai-complexity-notes), `CC-BY-4.0`), and **Isaac Gibbs & Emmanuel J. Candès** (NeurIPS 2021, *Adaptive Conformal Inference Under Distribution Shift*) — cited in `Helion` for clean-room conceptual inspiration on negative oracle mutation self-testing, dual-mode sandbox isolation, Critically Damped GENERIC Lyapunov stopping energy, metric-polar and zero-SFU dyadic spinor geometry, looped weight-space snapping, fresh-context adversarial auditing, and online conformal calibration.
- **James Jackson** ([`SymbioteOS`](https://github.com/jacksonjp0311-gif/symbioteos), `MIT`) — for clean-room conceptual inspiration on drift coherence, cellular sheaf arbitration, stateless spike bypass, micro-verifiers, and idle-tab pacing.
- **M. T. Flatt** ([`arXiv:2612.41419`](https://arxiv.org/abs/2612.41419)) and **A. C. Cem Say** ([`arXiv:2612.42871`](https://arxiv.org/abs/2612.42871)) — whose December 2026 modular cnoidal gauge-fork and sublogarithmic-space `2QCFA` theorems form Pillars 2 and 3 of this synthesis.
- **P. S. H. S (`@pshs04`, P. Hernandez) & Cole Studer (`@photoncmndr`)** ([`mariobro-3/poincare-ecog`](https://github.com/mariobro-3/poincare-ecog), `MIT` / `CC-BY-4.0`, Dec 2026) — for *The Genesis Operator, Method 2, and Finite-Horizon Spectral Ball Certification* (Warburg $s^{-1/2}$ constant-phase bisector, Method 2 prime zero-tension granules, finite Möbius/Kalmár dual resolvents, zero-wall anti-buckling stiffness, Cayley–Schur passivity defect, and retired dead-end guardrails).
- **Arithmetic Tensor Geometry (ATG) & [`constantterm/gln`](https://github.com/constantterm/gln)** (`Apache-2.0`, Dec 2026) — for conceptual inspiration on `WeilMeasure` sub-unit quaternion resonance kernels, `3×4` convex-hull half-perimeter cost, `CAT(0)` Reshetnyak `PFun.quad`, Cayley expander routing, and cofinite prime resilience *(referenced solely for these elementary structures; `QCPF` imports zero code from `gln` and does not rely on its un-audited global number-theory claims)*.
- **Harold White, Jerry Vera, Andre Sylvester & Leonard Dudzinski** (*Phys. Rev. Research* 8, 013264, March 9, 2026) — for peer-reviewed acoustic-vacuum emergent quantization independently reinforcing classical dispersive continuum foundations.

## How to Cite

```bibtex
@article{rainwater2026biphasic,
  author  = {Rainwater, Michael},
  title   = {Biphasic Spinor--Soliton Possibility Fields: Unifying Classical Soliton Mechanics, Modular Cnoidal Gauge Forks, Open-Quantum Lindblad Collapse, and Bilateral Ephaptic Neurodynamics in Bounded-Memory Neural Networks},
  year    = {2026},
  month   = dec,
  url     = {https://github.com/Vibin6up/QCPF}
}
```

---

## 9. Comprehensive Verified Bibliography

### A. Core Unifying Breadcrumbs & Soliton / Modular Field Theory
- **Korobochka (`@cirnosad`) (2025, Nov 28).** *Quantum Mechanics from the Schwinger Limit: A Wave-Based Construction.* 34 pp. booklet.
- **Korobochka (`@cirnosad`) (2025, Dec 31).** *Relativistic Soliton Mechanics.* Draft monograph, 104 pp.
- **`evaccorp/HexODE` (2026, Dec 29).** *Peel-to-PRNG-Noise: Chiral $S^2$-LLG Hex Field Equation, Coupled `ExactXAXB` Variational Dynamics, SpinorFlow v3 & Pure-CUDA Self-Play RL.* Open repository: [`github.com/evaccorp/HexODE`](https://github.com/evaccorp/HexODE) (`LicenseRef-MITNC-1.0`; cited strictly as clean-room mathematical/spectroscopic literature — zero source code, PTX, or weights imported into `QCPF` or `Holofield`).
- **Landau, L. D., & Lifshitz, E. M. (1935).** On the theory of the dispersion of magnetic permeability in ferromagnetic bodies. *Phys. Z. Sowjetunion*, 8, 153–169; **Gilbert, T. L. (2004).** A phenomenological theory of damping in ferromagnetic materials. *IEEE Trans. Magn.*, 40(6), 3443–3449.
- **Dzyaloshinskii, I. (1958).** A thermodynamic theory of 'weak' ferromagnetism of antiferromagnetics. *J. Phys. Chem. Solids*, 4(4), 241–255; **Moriya, T. (1960).** Anisotropic superexchange interaction and weak ferromagnetism. *Phys. Rev.*, 120(1), 91–98; **Bogdanov, A. N., & Yablonskii, D. A. (1989).** Thermodynamically stable "vortices" in magnetically ordered crystals. The mixed state of magnets. *Sov. Phys. JETP*, 68(1), 101–103.
- **Marchenko, V. A., & Pastur, L. A. (1967).** Distribution of eigenvalues for some sets of random matrices. *Math. USSR-Sb.*, 1(4), 457–483; **Dettmers, T., Pagnoni, A., Holtzman, A., & Zettlemoyer, L. (2023).** QLoRA: Efficient Finetuning of Quantized LLMs. *NeurIPS 2023*, `arXiv:2305.14314`.
- **Flatt, M. T. (2026, Dec 29).** *Quantum Yang–Mills Existence, Non-Classical Duality, and the $\Delta_0 = 1/64$ Spectral Mass Gap.* `arXiv:2612.41419` (BitPrism / Modular Waveform Mechanics $\Sigma_{\mathrm{MM}}$).
- **Say, A. C. C. (2026, Dec 26).** *Polynomial-time quantum advantage in language recognition for all sublogarithmic space bounds.* `arXiv:2612.42871` [`quant-ph`, `cs.CC`].
- **Woinowsky-Krieger, S. (1950).** The Effect of an Axial Force on the Vibration of Hinged Bars. *Journal of Applied Mechanics*, 17(1), 35–36.
- **Heimburg, T., & Jackson, A. D. (2005, July).** On soliton propagation in biomembranes and nerves. *PNAS*, 102(28), 9790–9795. DOI: `10.1073/pnas.0503823102`.
- **González-Pérez, A., Budvytyte, R., Mosgaard, L. D., Nissen, S., & Heimburg, T. (2014, Sept).** Penetration of action potentials during collision in the median and lateral giant axons of invertebrates. *Physical Review X*, 4(3), 031047. DOI: `10.1103/PhysRevX.4.031047`.
- **Zeeman, E. C. (1964).** Causality implies the Lorentz group. *Journal of Mathematical Physics*, 5(4), 490–493.
- **Hawking, S. W., King, A. R., & McCarthy, P. J. (1976).** A new topology for curved space–time which incorporates the causal, differential, and conformal structures. *Journal of Mathematical Physics*, 17(2), 174–181.
- **Malament, D. B. (1977).** The class of continuous timelike curves determines the topology of spacetime. *Journal of Mathematical Physics*, 18(7), 1399–1404.
- **Myrheim, J. (1978).** *Statistical Geometry.* CERN Preprint `TH-2538`.
- **Bombelli, L., Lee, J., Meyer, D., & Sorkin, R. D. (1987).** Space-time as a causal set. *Physical Review Letters*, 59(5), 521–524.
- **Lasenby, A., Doran, C., & Gull, S. (1998).** Gravity, gauge theories and geometric algebra. *Phil. Trans. R. Soc. Lond. A*, 356(1737), 487–582 (`arXiv:gr-qc/0405033`).
- **Doran, C., & Lasenby, A. (2003).** *Geometric Algebra for Physicists.* Cambridge University Press.
- **Gibbons, G. W., & Solodukhin, S. N. (2007).** The Geometry of Small Causal Diamonds. *Physics Letters B*, 649(4), 317–324 (`arXiv:hep-th/0703098`).
- **Roy, M., Sinha, D., & Surya, S. (2013).** Discrete geometry of a small causal diamond. *Physical Review D*, 87(4), 044046 (`arXiv:1212.0631`).

### B. Quantum-Like Cognition, Contextuality, GKSL/Lindblad Dynamics & Quantum Automata
- **Ambainis, A., & Watrous, J. (2002).** Two-way finite automata with quantum and classical states. *Theoretical Computer Science*, 287(1), 299–311 (`arXiv:cs/9901016`). DOI: `10.1016/S0304-3975(02)00138-X`.
- **Atmanspacher, H., Filk, T., & Römer, H. (2004).** Quantum Zeno features of bistable perception. *Biological Cybernetics*, 90(1), 33–40. DOI: `10.1007/s00422-003-0436-4`.
- **Busemeyer, J. R., Wang, Z., & Townsend, J. T. (2006).** Quantum dynamics of human decision-making. *Journal of Mathematical Psychology*, 50(3), 220–241. DOI: `10.1016/j.jmp.2006.01.003`.
- **Aerts, D. (2009).** Quantum structure in cognition. *Journal of Mathematical Psychology*, 53(5), 314–348. DOI: `10.1016/j.jmp.2009.04.005`.
- **Pothos, E. M., & Busemeyer, J. R. (2009).** A quantum probability explanation for violations of 'rational' decision theory. *Proceedings of the Royal Society B*, 276(1665), 2171–2178. DOI: `10.1098/rspb.2009.0121`.
- **Atmanspacher, H., & Filk, T. (2010).** A proposed test of temporal nonlocality in bistable perception. *Journal of Mathematical Psychology*, 54(3), 314–321. DOI: `10.1016/j.jmp.2009.12.001`.
- **Khrennikov, A. (2010).** *Ubiquitous Quantum Structure: From Psychology to Finance.* Springer. DOI: `10.1007/978-3-642-05101-2`.
- **Whitfield, J. D., Rodríguez-Rosario, C. A., & Aspuru-Guzik, A. (2010).** Quantum stochastic walks: A generalization of classical random walks and quantum walks. *Physical Review A*, 81(2), 022323 (`arXiv:0905.2942`).
- **Asano, M., Ohya, M., Tanaka, Y., Basieva, I., & Khrennikov, A. (2011).** Quantum-like model of brain's functioning: Decision making from decoherence. *Journal of Theoretical Biology*, 281(1), 56–64. DOI: `10.1016/j.jtbi.2011.04.022`.
- **Bertoni, A., Bianchi, M. P., & D'Alessandro, F. (2012).** Regularity of languages defined by formal series with isolated cut point. *RAIRO – Theoretical Informatics and Applications*, 46(4), 479–493.
- **Busemeyer, J. R., & Bruza, P. D. (2012; 2nd ed. Nov 2024).** *Quantum Models of Cognition and Decision* (2nd ed.). Cambridge University Press. DOI: `10.1017/9781009205351`.
- **Fuss, I. G., & Navarro, D. J. (2013).** Open parallel cooperative and competitive decision processes: A potential provenance for quantum probability decision models. *Topics in Cognitive Science*, 5(4), 818–843. DOI: `10.1111/tops.12045`.
- **Pothos, E. M., & Busemeyer, J. R. (2013).** Can quantum probability provide a new direction for cognitive modeling? *Behavioral and Brain Sciences*, 36(3), 255–274. DOI: `10.1017/S0140525X12001525`.
- **Yakaryılmaz, A., & Say, A. C. C. (2013).** Proving the power of postselection. *Fundamenta Informaticae*, 123(1), 107–134 (`arXiv:1111.3125`).
- **Khrennikov, A. (2014).** *Beyond Quantum.* Pan Stanford Publishing.
- **Wang, Z., Solloway, T., Shiffrin, R. M., & Busemeyer, J. R. (2014).** Context effects produced by question orders reveal quantum nature of human judgments. *PNAS*, 111(26), 9431–9436. DOI: `10.1073/pnas.1407756111`.
- **Dzhafarov, E. N., & Kujala, J. V. (2016).** Context-content systems of random variables: The Contextuality-by-Default theory. *Journal of Mathematical Psychology*, 74, 11–33 (`arXiv:1511.03516`).
- **Martínez-Martínez, I., & Sánchez-Burillo, E. (2016).** Quantum stochastic walks on networks for decision-making. *Scientific Reports*, 6, 23812. DOI: `10.1038/srep23812`.
- **Dzhafarov, E. N., & Kujala, J. V. (2017).** Probabilistic foundations of contextuality. *Fortschritte der Physik*, 65(6–8), 1600040 (`arXiv:1604.08412`).
- **Flatt, K., Barnett, S. M., & Croke, S. (2017).** Gleason-Busch theorem for sequential measurements. *Physical Review A*, 96(6), 062125.
- **Kvam, P. D., Busemeyer, J. R., & Pleskac, T. J. (2021).** Temporal oscillations in preference strength provide evidence for an open system model of constructed preference. *Scientific Reports*, 11, 8169. DOI: `10.1038/s41598-021-87659-0`.
- **Pothos, E. M., & Busemeyer, J. R. (2022).** Quantum Cognition. *Annual Review of Psychology*, 73, 749–778. DOI: `10.1146/annurev-psych-033020-123501`.
- **Khrennikov, A. (2026, Jan).** Quantum-like Cognition and Decision-Making: Interpretation of Phases in Quantum-like Superposition. *Entropy*.
- **Flatt, K., & Bae, J. (2026).** Contextual advantages across two-state discrimination strategies. *New Journal of Physics*, 28, 044509 (`arXiv:2511.04100`). DOI: `10.1088/1367-2630/ae5a53`.
- **Asano, M., & Khrennikov, A. (2026, Apr).** Open-quantum cognitive beats and decision escape. `arXiv:2604.18643`.
- **Basu, A. (2026, Oct).** Quantum-Like Spatial Decision Dynamics: A Falsifiable Model of Cue-Order Effects in Immersive Navigation. `arXiv:2610.07336`.
- **Ho, C. (2026, Oct).** Density-Matrix Reinforcement Learning (`DMRL`). `arXiv:2610.17214`.
- **van Valkenhoef, C., Schuman, C., Kriegeskorte, N., & Walther, P. (2026, Oct).** Distributional signatures of computation: inferring mechanisms from computation time distributions. `arXiv:2610.23607`.
- **Chuklanov, P. (2026, Nov).** Empirical De-Quantization and Norm-Controlled Spectral Audit of Quantum Cognition Machine Learning in an Emerging Equity Market. `arXiv:2611.33942`.
- **Kopel, E. (2026, Nov).** Does a label survive the loop? A screen of necessary physical conditions for a self-measuring system, with a pre-registered test on fly connectomes. `arXiv:2611.23320`.
- **Miura, U., & Hayakawa, H. (2026, Nov).** Topological flat bands from nonlinear periodic motion. `arXiv:2611.13591`.
- **Fernández de Bobadilla, A., Müller-Rigat, G., et al. (2026, Dec 18).** On Lindblad Dynamics Under Normalized Generators. `arXiv:2612.31474`.
- **Kanjilal, S., & Catani, L. (2026, Dec 19).** Contextuality in sequential analogues of tripartite Bell scenarios. `arXiv:2612.32535`.
- **Sirenko, V. (2026, Dec 19).** Candidate Open-Quantum-System Design Principles from Biological Magnetoreceptors to Biomimetic Spin Qubits: Subnormalized Dynamics and Candidate Control Strategies. `arXiv:2612.32487`.
- **Faccio, D. (2026, Dec).** A witness of nonclassical information integration in artificial and living systems. `arXiv:2612.37608`.
- **Simon, C. (2026, Dec).** Why a conscious workspace might benefit from quantum memory. `arXiv:2612.37411`.
- **Robert, W., Nambi, S. A., Mahibha, C. J., & Saniga, M. (2026, Dec).** Contextuality degrees of multi-qubit Pauli configurations as cubic traces. `arXiv:2612.42128`.

### C. Quantum Neurobiology Triage
- **Tegmark, M. (2000).** The importance of quantum decoherence in brain processes. *Physical Review E*, 61(4), 4194–4206 (`arXiv:quant-ph/9907009`).
- **Fisher, M. P. A. (2015).** Quantum cognition: The possibility of processing with nuclear spins in the brain. *Annals of Physics*, 362, 593–602 (`arXiv:1508.05929`).
- **Hore, P. J., & Mouritsen, H. (2016).** The Radical-Pair Mechanism of Magnetoreception. *Annual Review of Biophysics*, 45, 299–344.
- **Player, T. C., & Hore, P. J. (2018).** Posner qubits: spin dynamics of entangled $\mathrm{Ca_9(PO_4)_6}$ molecules and their role in neural processing. *J. R. Soc. Interface*, 15(147), 20180494.
- **Babcock, N. S., Montes-Cabrera, G., Oberhofer, K. E., Chergui, M., Celardo, G. L., & Kurian, P. (2024).** Ultraviolet Superradiance from Mega-Networks of Tryptophan in Biological Architectures. *J. Phys. Chem. B*, 128(17), 4035–4046.
- **Liu, Z., Chen, Y.-C., & Ao, P. (2024, Aug).** Entangled biphoton generation in the myelin sheath. *Physical Review E*, 110(2), 024402.
- **Kurian, P. (2025).** Computational capacity of life in relation to the universe. *Science Advances*, 11, eadt4623.
- **Straub, J. S., Patel, M. L., Nowotarski, M. S., Rao, L., Turiansky, M. E., Fisher, M. P. A., & Helgeson, M. E. (2025, Mar).** Evidence for a possible quantum effect on the formation of lithium-doped amorphous calcium phosphate from solution. *PNAS*.
- **Gassab, L., Pusuluk, O., & Craddock, T. J. A. (2026, Feb).** Lindblad modeling of tubulin tryptophan excitonic superradiance and disorder. *Entropy*.
- **Zadeh-Haghighi, H., ..., Simon, C., & Craddock, T. J. A. (2026, Feb).** Nuclear-spin magnesium isotope effects on tubulin polymerization. *Science Advances*.
- **Rishabh, Zadeh-Haghighi, H., & Simon, C. (2026, Nov).** The radical pair mechanism can generate nuclear-spin entanglement. `arXiv:2611.17497`.
- **Awad, I. A., Bowen, W. P., ..., Plenio, M. B., ..., Wong, W. P. (2026, Dec 4).** Sensing Life Beyond the Classical Limit: Quantum Biotechnology from Cell to Clinic. `arXiv:2612.07508`.
- **Lew, C. T.-K., Grant, E. S., Broadway, D. A., ..., Yu, H., et al. (2026, Dec 15).** Coherent spin control of an engineered fluorescent protein at room temperature. `arXiv:2612.25583`.

### D. Wave, Oscillatory, Madelung, Spinor, Sheaf & Constant-Memory Neural Architectures
- **Lohe, M. A. (2009).** Non-Abelian Kuramoto models and synchronization. *J. Phys. A: Math. Theor.*, 42(39), 395101.
- **Trabelsi, C., et al. (2018).** Deep Complex Networks. *ICLR 2018* (`arXiv:1705.09792`).
- **Cohen, T. S., Weiler, M., Kicanaoglu, B., & Welling, M. (2019).** Gauge Equivariant Convolutional Networks and the Icosahedral CNN. *ICML 2019* (`arXiv:1902.04615`).
- **Parcollet, T., et al. (2019).** Quaternion Recurrent Neural Networks. *ICLR 2019* (`arXiv:1806.04418`).
- **Frady, E. P., Kent, S. J., Olshausen, B. A., & Sommer, F. T. (2020, Dec).** Resonator Networks, 1: An Efficient Solution for Factoring High-Dimensional, Distributed Representations of Data Structures. *Neural Computation*, 32(12), 2311–2388 (`arXiv:2007.03748`).
- **Vanchurin, V. (2020, Aug).** The World as a Neural Network. *Entropy*, 22(11), 1210 (`arXiv:2008.01540`).
- **Katsnelson, M. I., & Vanchurin, V. (2021).** Emergent Quantumness in Neural Networks. *Foundations of Physics*, 51, Article 94 (`arXiv:2012.05082`).
- **Rusch, T. K., & Mishra, S. (2021).** Coupled Oscillatory Recurrent Neural Network (`coRNN`). *ICLR 2021* (`arXiv:2010.00951`).
- **Banino, A., Balaguer, J., & Blundell, C. (2021, July).** PonderNet: Learning to Ponder. `arXiv:2107.05407`.
- **Rusch, T. K., Chamberlain, B. P., Rowbottom, J., Mishra, S., & Bronstein, M. M. (2022).** Graph-Coupled Oscillator Networks (`GraphCON`). *ICML 2022* (`arXiv:2202.02296`).
- **Bodnar, C., Di Giovanni, F., Chamberlain, B. P., Liò, P., & Bronstein, M. M. (2022).** Neural Sheaf Diffusion. *NeurIPS 2022* (`arXiv:2202.04579`).
- **Marcucci, G., Caramazza, P., & Shrivastava, S. (2023, Feb).** Aqua-PACMANN: Reservoir Computing Exploiting Hydrodynamics. `arXiv:2302.01978`.
- **Ruhe, D., Brandstetter, J., & Forré, P. (2023).** Clifford Group Equivariant Neural Networks (`CGENN`). *NeurIPS 2023* (`arXiv:2305.11141`).
- **Keller, T. A., Lyle, C., & Welling, M. (2024).** Traveling Waves Encode the Recent Past and Enhance Sequence Modeling. *ICLR 2024* (`arXiv:2309.08045`).
- **Yeung, C., Zou, Z., Jeong, Y., Huang, S., Bastian, N., & Imani, M. (2024, May).** Generalized Holographic Reduced Representations (`GHRR`). `arXiv:2405.09689`.
- **Zhou, Y., MacPhee, C., Zhou, T., & Jalali, B. (2024, July).** Physical Data Embedding for Memory Efficient AI (Nonlinear Schrödinger Network). `arXiv:2407.14504`.
- **Miyato, T., Löwe, S., Geiger, A., & Welling, M. (2025).** Artificial Kuramoto Oscillatory Neurons (`AKOrN`). *ICLR 2025 Oral* (`arXiv:2410.13821`).
- **Rusch, T. K., & Rus, D. (2025).** Oscillatory State-Space Models (`LinOSS`). *ICLR 2025 Oral* (`arXiv:2410.03943`).
- **Boyer, J., Rusch, T. K., & Rus, D. (2025, May).** Learning to Dissipate Energy in Oscillatory State-Space Models (`D-LinOSS`). `arXiv:2505.12171`.
- **Wu, H., Liu, S., Ye, X., & Zhou, H. (2025, May).** A parameterized Wasserstein Hamiltonian flow approach for solving the Schrödinger equation. `arXiv:2505.11762`.
- **Correa, T. (2026, May).** Solitonic Construction of Artificial Neural Networks from Nonlinear Field Theory. `arXiv:2605.27568`.
- **Li, Y., Pandey, B. L., Sah, R., Han, A., Mostajeran, C., Jawanpuria, P., & Mishra, B. (2026, May; NeurIPS 2026).** `iMuon`: Intrinsic Spectral Optimization on Riemannian Matrix Manifolds. `arXiv:2605.09238`.
- **Dai, J., & Song, Y. (2026, May; NeurIPS 2026 Spotlight).** Winfree Oscillatory Neural Network (`WONN`). `arXiv:2605.20922`.
- **Kamiya, K., Koyama, M., ..., & Matsuo, Y. (2026, Aug).** Steering Recurrent Reasoners at Inference Time with Readout Feedback (`RoFB`). `arXiv:2608.24136`.
- **Ilanyan, H. (2026, NeurIPS).** Grouping as Smoothing: Better Object Discovery Can Erase Local Appearance.
- **Li, X., Mukuta, Y., Yang, X., Ye, Y., & Harada, T. (2026, Sept).** $\mathbb{SL}(n)$ Representation Learning: An Intrinsic Mixed-Curvature Space. `arXiv:2609.15083`.
- **Jia, Z. (2026, Oct).** Non-Commutative Lie-Algebraic State-Space Models: Finite-Division Variety Laws, Semidirect Cascades, and Gradient Saddle Escape. `arXiv:2610.00329`.
- **Kamiya, K., & Nicholls, J. (2026, Oct).** Clifford Sheaf Neural Networks (`CSNN`). `arXiv:2610.01322`.
- **Van Looy, J.-W., Trenta, A., Gravina, A., Borgi, A., Zanchetta, F., Liò, P., Bacciu, D., & Fioresi, R. (2026, Oct; ICLR 2027 Sub.).** Oscillatory Neural Dynamics over Sheaves (`ONDA`). `arXiv:2610.10018`.
- **Li, P., et al. (2026, Oct).** `InfiLoop`: Scaling to Tens of Thousands of Test-Time Iterations. `arXiv:2610.11570`.
- **O'Keeffe, K. P. (2026, Oct).** Beyond 11/16: dense Kuramoto networks that resist synchrony. `arXiv:2610.21271`.
- **Zhao, Y., & Tang, Y. (2026, Oct).** Phase Kernel Lifts Capacity of Dense Associative Memory (`S-Hop`). `arXiv:2610.21493`.
- **Sheng, E.-W., Kang, B. S., Lin, Y., Khan, D., & Anandkumar, A. (2026, Oct).** $\mathrm{SU}(2)$-Equivariant Spinor Message Passing for Molecular Magnetism (`eSpinor`). `arXiv:2610.29111`.
- **Wolf, A. A. (2026, Nov).** Oscillatory Processing Units as a computing substrate for biomimetic intelligence. `arXiv:2611.13840`.
- **Song, Z.-Y., et al. (2026, Nov).** A phase diagram for training and inference in language models. `arXiv:2611.19848`.
- **Barmase, S. (2026, Nov).** Quaternion-Tucker ZigZag Networks. `arXiv:2611.33983`.
- **Liu, J., Guo, ..., Wang, et al. (2026, Nov).** Rectifying Latent Dynamics inside Looped Transformers (`RLD`). `arXiv:2611.37814`.
- **Anselmi, D. (2026, Nov).** Exact Solutions and Topological Phase Transitions to Boolean Logic in Minimal RNNs. `arXiv:2611.38168`.
- **Feng, Y. (2026, Dec).** `Born-FTT`: Quantum-Inspired Density Estimation via Neural Functional Tensor Trains. `arXiv:2612.04912`.
- **Dağlı, V., Dağlı, Z., & Dağlı, D. (2026, Dec).** Machine-Checked Single-Seed Procedural XOR and Complete Two-Input Boolean Expressivity in Lean 4: Constant-Storage Complex Quadratic Boundary Neurons. `arXiv:2612.10752`.
- **Xiao, Y. (2026, Dec).** Auditing and Extending Constant-Memory Hybrid Reasoning Models (`EdgeRock-4B`). `arXiv:2612.10981`.
- **Katayose, T. (2026, Dec).** Backpropagation-Free Local Unsupervised Learning on Recurrent Neural Circuits. `arXiv:2612.12218`.
- **Ju, J., & Lee, M. (2026, Dec).** `LiTe`: A Linear Probe Is Enough to Stop Latent Reasoning. `arXiv:2612.12575`.
- **Padilla-Loyola, A., Valenzuela, ..., Márquez, ..., & Muñoz (2026, Dec).** Energy-Guided Functional Flow Matching for Soliton Generation. `arXiv:2612.17043`.
- **Guo, P., Zhang, ..., Yuan, et al. (2026, Dec).** Delta-Softmax Attention: Unbounded Recall with Key-Selective Erasure and Constant-Memory Scaling. `arXiv:2612.20844`.
- **Ebrahimi, A. (2026, Dec).** Quantum HiPPO State-Space Memory via Schrödingerization, LCHS, and QSVT. `arXiv:2612.26402`.
- **Zhang, Y. (2026, Dec).** `Loop-PNN`: Recurrent Depth for Physics-Based Oscillator Networks. `arXiv:2612.26501`.
- **Niu, X. (2026, Dec).** Quantum-Inspired Contrastive Mixture-of-Experts for Continuous Control. `arXiv:2612.29460`.
- **Ikeda, H. (2026, Dec).** Phase locking and long-range order in the 1D Kuramoto model with hyperuniform frequencies. `arXiv:2612.33099`.
- **Escrig, G., & Martin-Delgado, M. A. (2026, Dec).** Self-Consistent Quantum Bayes Neurons. `arXiv:2612.35082`.
- **Yu, B., & Kim, J. (2026, Dec).** `Padong`: Continuous-Time Wave Sequence Architecture for Asynchronous Trajectories and Oscillatory Systems. `arXiv:2612.38462`.
- **Lee, S. Y., Lee, R., & Yang, Y. S. (2026, Dec; ICLR 2027).** Pay at the Event: Event-Conditioned Recurrent State Tracking and Associative Recall (`FLINT`+`EGAM`). `arXiv:2612.38664`.
- **Zhang, S., & Ching, S. (2026, Dec 24).** Emergent oscillations as a phase code for sequential memory in recurrent networks. `arXiv:2612.40120`.
- **Yu, B. (2026, Dec).** Dual-Interaction Wave Dynamics: Phase-Coherent Interference and Dissipative Integration in Computational Wave Systems (`DIWD`). `arXiv:2612.40287`.

### E. Cortical Waves, Ephaptic Coupling, Dendritic Collapse, Hippocampal Sweeps & Dual-Hemisphere Neurobiology
- **Larkum, M. E., Zhu, J. J., & Sakmann, B. (1999, Mar).** A new cellular mechanism for coupling inputs arriving at different cortical layers. *Nature*, 398, 338–341.
- **Sperry, R. W. (1982).** Some effects of disconnecting the cerebral hemispheres. *Science*, 217(4566), 1223–1226.
- **Wolford, G., Miller, M. B., & Gazzaniga, M. S. (2000).** The left hemisphere's role in hypothesis formation. *J. Neurosci.*, 20(6), RC64.
- **Gazzaniga, M. S. (2000).** Cerebral specialization and interhemispheric communication. *Brain*, 123(7), 1293–1326.
- **Poeppel, D. (2003).** The analysis of speech in different temporal integration windows: cerebral lateralization as 'asymmetric sampling in time'. *Speech Communication*, 41(1), 245–255.
- **Freeman, W. J. (2004, Sept).** Origin, structure, and role of background EEG activity (Parts 1 & 2). *Clinical Neurophysiology*, 115(9), 2077–2107.
- **Rogers, L. J., Zucca, P., & Vallortigara, G. (2004).** Advantages of having a lateralized brain. *Proc. R. Soc. B*, 271(Suppl. 6), S420–S422.
- **Ghirlanda, S., & Vallortigara, G. (2004).** The evolution of brain lateralization. *Proc. R. Soc. B*, 271, 853–857.
- **Sherman, S. M., & Guillery, R. W. (2006).** *Exploring the Thalamus and Its Role in Cortical Function.* MIT Press.
- **McGilchrist, I. (2009 / 2021 / 2026).** *The Master and His Emissary* (Yale Univ. Press); *The Matter with Things* (Perspectiva Press); *Boyle Lecture 2026*, *Zygon*.
- **Fröhlich, F., & McCormick, D. A. (2010, July).** Endogenous electric fields may guide neocortical network activity. *Neuron*, 67(1), 129–143.
- **Anastassiou, C. A., Perin, R., Markram, H., & Koch, C. (2011, Feb).** Ephaptic coupling of cortical neurons. *Nature Neuroscience*, 14(2), 217–223.
- **Palmer, L. M., Schulz, J. M., Murphy, S. C., Ledergerber, D., Murayama, M., & Larkum, M. E. (2012).** The cellular basis of $\mathrm{GABA}_B$-mediated interhemispheric inhibition. *Science*, 335(6071), 989–993.
- **Giraud, A.-L., & Poeppel, D. (2012).** Cortical oscillations and speech processing. *Nature Neuroscience*, 15(4), 511–517.
- **Paxinos, G., Watson, C., Rosa, M. G. P., Petrides, M., & Tokuno, T. (2012).** *The Marmoset Brain in Stereotaxic Coordinates.* Academic Press.
- **Larkum, M. (2013, Mar).** A cellular mechanism for cortical associations. *Trends in Neurosciences*, 36(3), 141–151.
- **Wimmer, R. D., Schmitt, L. I., Davidson, T. J., Nakajima, M., Deisseroth, K., & Halassa, M. M. (2015, Oct).** Thalamic control of sensory selection in divided attention. *Nature*, 526, 705–709.
- **Takahashi, N., Oertner, T. G., Hegemann, P., & Larkum, M. E. (2016, Dec).** Active cortical dendrites modulate perception. *Science*, 354, 1587–1590.
- **Bittner, K. C., Milstein, A. D., Grienberger, C., Romani, S., & Magee, J. C. (2017, Sept).** Behavioral time scale synaptic plasticity underlies CA1 place fields. *Science*, 357, 1033–1036.
- **Pinto, Y., et al. (2017).** Split-brain: divided perception but undivided consciousness. *Brain*, 140(5), 1231–1237.
- **Anastasiades, P. G., Marlin, J. J., & Carter, A. G. (2018).** Cell-Type Specificity of Callosally Evoked Excitation and Feedforward Inhibition in the Prefrontal Cortex. *Cell Reports*, 22(3), 679–692.
- **Chiang, C.-C., Shivacharan, R. S., Wei, X., Gonzalez-Reyes, L. E., & Durand, D. M. (2019, Jan).** Slow periodic activity in the longitudinal hippocampal slice can self-propagate non-synaptically by ephaptic coupling. *J. Physiol.*, 597(1), 249–269.
- **Flinker, A., Doyle, W. K., Mehta, A. D., Devinsky, O., & Poeppel, D. (2019).** Spectrotemporal modulation provides a unifying framework for auditory cortical asymmetries. *Nature Human Behaviour*, 3(4), 393–405.
- **Albouy, P., Benjamin, L., Morillon, B., & Zatorre, R. J. (2020).** Distinct sensitivity to spectrotemporal modulation supports brain asymmetry for speech and melody. *Science*, 367, 1043–1047.
- **Davis, Z. W., Muller, L., Martinez-Trujillo, J., Sejnowski, T., & Reynolds, J. H. (2020, Nov).** Spontaneous travelling cortical waves gate perception in behaving primates. *Nature*, 587, 432–436.
- **Güntürkün, O., Ströckens, F., & Ocklenburg, S. (2020).** Brain lateralization: A comparative perspective. *Physiological Reviews*, 100(3), 1019–1063.
- **Kay, K., Chung, J. E., Sosa, M., Schor, J. S., ..., & Frank, L. M. (2020, Feb).** Constant sub-second cycling between representations of possible futures in the hippocampus. *Cell*, 180(3), 552–567.e25.
- **Majka, P., et al. (2020).** Open access resource for cellular-resolution analyses of corticocortical connectivity in the marmoset monkey. *Nature Communications*, 11, 1133.
- **Suzuki, M., & Larkum, M. E. (2020, Feb).** General anesthesia decouples cortical pyramidal neurons. *Cell*, 180(4), 666–676.e13.
- **Shine, J. M. (2021, Apr).** The thalamus integrates the macrosystems of the brain. *Progress in Neurobiology*, 199, 101951.
- **Bhattacharya, S., Donoghue, J. A., Mahnke, M., Brincat, S. L., Brown, E. N., & Miller, E. K. (2022, June).** Propofol anesthesia alters cortical traveling waves. *J. Cogn. Neurosci.*, 34(7), 1274–1286.
- **Pang, J. C., et al. (2023, June).** Geometric constraints on human brain function. *Nature*, 618, 566–574.
- **Pinotsis, D. A., Fridman, G., & Miller, E. K. (2023, July).** Cytoelectric coupling: Electric fields sculpt neural activity and "tune" the brain's infrastructure. *Progress in Neurobiology*, 226, 102465.
- **Pinotsis, D. A., & Miller, E. K. (2023, Sept).** In vivo ephaptic coupling allows memory network formation. *Cerebral Cortex*, 33(18), 9877–9895 (`bhad251`).
- **Skibbe, H., et al. (2023).** The Brain/MINDS Marmoset Connectivity Resource. *PLOS Biology*, 21(6), e3002158.
- **Watakabe, A., et al. (2023).** Local and long-distance organization of prefrontal cortex circuits in the marmoset brain. *Neuron*, 111(14), 2258–2273.e10.
- **Szczupak, D., Schaeffer, D. J., ..., Lent, R., & Silva, A. C. (2024).** Direct interhemispheric cortical communication via thalamic commissures. *Cerebral Cortex*, 34(1), bhad394.
- **Gou, L., et al. (2025, July).** Single-neuron projectomes of macaque prefrontal cortex reveal refined axon targeting and arborization. *Cell*, 188, 1–19.
- **Vollan, A. Z., Gardner, R. J., Moser, M.-B., & Moser, E. I. (2025, Feb/Mar).** Left-right-alternating theta sweeps in entorhinal-hippocampal maps of space. *Nature*, 639, 995–1005.
- **Santander, T., et al. (2025, Oct 28).** Full interhemispheric integration sustained by a fraction of posterior callosal fibers. *PNAS*, 122, e2520190122.
- **Broschard, M. B., Roy, J. E., Brincat, S. L., Mahnke, M. K., & Miller, E. K. (2025, Oct 29).** Evidence for an Active Handoff between Hemispheres during Target Tracking. *J. Neurosci.*, 45(44), e0841252025.
- **Chen, Z., Brincat, S. L., Lundqvist, M., Loonis, R. F., Warden, M. R., & Miller, E. K. (2026, Jan).** Oscillatory control of cortical space as a computational dimension. *Current Biology*, 36(2), 402–414.e5.
- **Vollan, A. Z., Gardner, R. J., Moser, M.-B., & Moser, E. I. (2026, Jan 27).** Attention-like regulation of theta sweeps in the brain's spatial navigation circuit. *bioRxiv*, `10.64898/2026.01.27.702083`.
- **Zolnik, T. A., Eickholt, B. J., Molnár, Z., & Larkum, M. E. (2026, Feb 18).** The layer 6b theory of attention. *Neuron*, 114(4), 565–582.
- **Maristany de Las Casas, P., ..., & Larkum, M. E. (2026, May).** Tuft dendrites in frontal motor cortex enable flexible learning. *Science*, `10.1126/science.adx4358`.
- **Flamant, C., Ghai, U., & Shimizu, K. (2026, May).** The Bicameral Model: Bidirectional Hidden-State Coupling Between Parallel Language Models. `arXiv:2605.11167`.
- **Wilhite, C., Frank, L. M., & Scanziani, M. (2026, June).** Hippocampal representations of possible futures predict motor output in the superior colliculus. *bioRxiv*, `10.64898/2026.06.12.731955`.
- **Sun, W., DiNicola, L. M., & Buckner, R. L. (2026, July).** Verbal versus Nonverbal Processing Leads to Generalized Hemispheric Laterality Effects that Span Multiple Networks. *eLife*.
- **Labache, L., Chopra, S., Zhang, X.-H., & Holmes, A. J. (2026, July).** Molecular and cellular correlates of human cortical lateralization. *Communications Biology*, `10.1038/s42003-026-10508-1`.
- **Smith, B., Kuhlmann, L., Roy, K., & Kowadlo, G. (2026, Aug).** In Two Minds about Lifelong Learning. `arXiv:2608.19514`.
- **Deng, S., Hu, Y., ..., Nedergaard, M., Wang, W., & Ding, F. (2026, Sept 2).** Astrocyte cell volume dynamics across cortical states and transitions. *Neuron*, `10.1016/j.neuron.2026.03.029`.
- **Shin, J. D., Satchell, M., Miller, P., & Jadhav, S. P. (2026, Sept 7).** REM sleep prefrontal high-frequency oscillation chains mediate distinct cortical–hippocampal reactivation patterns compared to NREM sleep. *eLife*, `110795`.
- **Tanno, S., et al. (2026, Oct 2).** Thalamocortical credit routing from the basal ganglia and cerebellum. *bioRxiv*, `10.64898/2026.10.02.755501`.
- **Huang, Z., et al. (2026, Oct 8).** Human Hippocampal Theta-Gamma Phase-Amplitude Coupling Signals the Distance to Remembered Goals. *bioRxiv*, `10.64898/2026.10.08.757608`.
- **Das, A., Zhang, J., Zabeh, E., Kolibius, L., Mohan, U., Ermentrout, B., & Jacobs, J. (2026, Oct 10).** Hidden Spirals Underlie Cortical Traveling Waves (`FOCUS`). *bioRxiv*, `10.1101/2025.11.03.686225`.
- **Broschard, M. B., Brincat, S. L., Loonis, R. F., & Miller, E. K. (2026, Nov 5).** Theta-based organization of information in the frontal cortex. *Cell Reports*, 45(11), 118262.
- **Kong, Y., Petras, K., Alexander, D. M., Rohaut, B., & Dugué, L. (2026, Nov/Dec).** Traveling waves in attention networks inherit the rhythms of sensory systems. *bioRxiv*, `10.64898/2026.11.04.763906`.
- **Kurth, A. C., & Asabuki, T. (2026, Nov 27).** Instruction Timing Governs Representational Competition in Behavioral Timescale Synaptic Plasticity. *bioRxiv*, `10.64898/2026.11.27.769609`.
- **Zhang, K., Ma, Y., Nguyen, M.-Q., Malone, T., & Gu, Y. (2026, Dec 1).** Arousal-associated astrocytic signaling regulates entorhinal coding and spatial learning. *bioRxiv*, `10.64898/2026.12.01.770617`.
- **He, Y., Wu, C., Pan, B., Zhang, X., Cai, D., Fang, F., & Wu, S. (2026, Dec).** Cognitive Map as Reference Path Measure: The Hippocampus as a Schrödinger Bridge Sampler. `arXiv:2612.02373`.
- **Brandt, S. P., McCarthy, M. M., & Kopell, N. J. (2026, Dec 3).** A dendritic, biophysical substrate for gamma-generating circuitry to control the gain of layer 5 pyramidal neurons. *bioRxiv*, `10.64898/2026.12.02.770851`.
- **Liu, M., Wang, M. B., Hwang, K., & Halassa, M. M. (2026, Dec 7).** The human thalamus selectively represents and updates contextual signals in dynamic environments. *Neuron*, `10.1016/j.neuron.2026.11.010`.
- **Gu, Z. K., Iyer, V., & Oskin, M. (2026, Dec 7).** Bicameral: Memory-Efficient Transformer via Latent Tensor Rematerialization. `arXiv:2612.12167`.
- **Scardecchia, M., & Zecchina, R. (2026, Dec).** Dendritic gating and persistent activity enable effective local learning in model recurrent networks. `arXiv:2612.30184`.
- **Salfi, F., Corigliano, D., Amicucci, G., & Ferrara, M. (2026, Dec 18).** Slow-oscillation phase gates the recruitment of stereotyped cortical responses during human deep sleep. *bioRxiv*, `10.64898/2026.12.11.770779`.
- **Qi, Y., Yin, N., ..., Liang, Z., & Ma, Z. (2026, Dec 21).** Multi-second cortical waves maintain hierarchical alignment across species and consciousness states with speed scaling allometrically. *bioRxiv*, `10.64898/2026.12.18.775145`.
- **Hamilton, L. H. W., Stevenson, N. J., Pang, J. C., ..., Breakspear, M., ..., & Roberts, J. A. (2026, Dec 22).** Geometric and non-geometric contributions to cortex-wide responses following local neural perturbation. *bioRxiv*, `10.64898/2026.12.20.775630`.
- **Yaeger, C. E., Mojica Soto-Albors, R., Liu, W., Beltramini, A., & Harnett, M. T. (2026, Dec 23).** Dendritic plateau potentials drive rapid plasticity and learning in the neocortex. *Nature*, `10.1038/s41586-026-11327-4`.
- **Kataria, A. (2026, Dec 23).** Bicameral-LM: Hemispheric Layer Partitioning and Internal Verifier Dynamics in Recursive Self-Training. *Preprints.org*, `10.20944/preprints202612.2502.v1`.
- **Pinotsis, D. A., & Miller, E. K. (2026).** Ephaptic coupling can explain variability in neural activity. *Cerebral Cortex*, 36(6), `bhag098`.
- **Kang, J. U., Snyder, L. H., & Mooshagian, E. (2026).** A causal role for the posterior corpus callosum in bimanual coordination. *PNAS*, 123, e2516541123.
- **Shi, L., & Xue, G. (2026, Dec).** Engagement-Dependent Neural Entrainment Underlies Dissociable tACS Effects on Item and Sequence Working Memory. *eLife*, `10.7554/eLife.111966.1`.
- **Bonnasse-Gahot, L., & Pallier, C. (2026).** Left-right asymmetry in predicting brain activity from LLMs' representations emerges with their formal linguistic competence. *Neurobiology of Language* (`arXiv:2602.12811`).
- **Sherman, M. T., Fountas, Z., Seth, A. K., & Roseboom, W. (2022).** Trial-by-trial predictions of subjective time from human brain activity. *Nature Human Behaviour*, 6, 1551–1562.

### D. Genesis Operator, Prime-Tension Lattices, Modularity, `CAT(0)` Sheaves & Acoustic Continuum Foundations
- **P. S. H. S (`@pshs04`, P. Hernandez) & Studer, C. (`@photoncmndr`) (2026, Dec).** *The Genesis Operator, Method 2, and Finite-Horizon Spectral Ball Certification: Geometric Structure, Weil Positivity & the Riemann Hypothesis, Certified Bounds, and Engineering Applications.* Open-source archive: [`mariobro-3/poincare-ecog`](https://github.com/mariobro-3/poincare-ecog) (`MIT` / `CC-BY-4.0`). *(Note: finite-horizon certified through $L \le 1.35\text{–}1.50$; uniform $L \to \infty$ RH remains open.)*
- **`constantterm/gln` (2026, Dec 29).** Anonymous Lean 4 formalization archive (`Apache-2.0`, [`github.com/constantterm/gln`](https://github.com/constantterm/gln)) — referenced solely for elementary `WeilMeasure`, `HalfPerimeter`, `CAT(0)` `PFun.quad`, Cayley expander `Routing`, and cofinite `Code` structures (zero code imported; broader global theorems under external kernel audit).
- **White, H., Vera, J., Sylvester, A., & Dudzinski, L. (2026, Mar 9).** Emergent Quantization from a Dynamic Vacuum. *Physical Review Research*, 8, 013264. DOI: `10.1103/l8y7-r3rm`.
- **Maxwell, J. C. (1865).** A Dynamical Theory of the Electromagnetic Field. *Phil. Trans. R. Soc. Lond.*, 155, 459–512.
- **Whittaker, E. T. (1903, 1904).** On the Partial Differential Equations of Mathematical Physics (*Math. Ann.* 57:333–355); On an Expression of the Electromagnetic Field due to Electrons by Means of Two Scalar Potential Functions (*Proc. LMS* s2-1:367–372).
- **Williamson, J. G., & van der Mark, M. B. (1997).** Is the Electron a Photon with Toroidal Topology? *Ann. Fond. Louis de Broglie*, 22(2), 133–160.
- **Rall, W. (1959).** Branching dendritic trees and motoneuron membrane resistivity. *Exp. Neurol.*, 1(5), 491–527; **Bédard, C., & Destexhe, A. (2009).** Macroscopic models of local field potentials and the apparent $1/f$ noise in brain activity. *Biophys. J.*, 96(7), 2589–2603; **Monai, H., et al. (2016).** *Nature Communications*, 7, 11100.
- **Lubotzky, A., Phillips, R., & Sarnak, P. (1988).** Ramanujan graphs. *Combinatorica*, 8(3), 261–277.
- **Abramsky, S., & Brandenburger, A. (2011).** The sheaf-theoretic structure of non-locality and contextuality. *New J. Phys.*, 13, 113036.
- **Slepian, D., & Pollak, H. O. (1961).** Prolate spheroidal wave functions, Fourier analysis and uncertainty, I. *Bell Syst. Tech. J.*, 40, 43–63.
- **Rump, S. M. (2010).** Verification methods: Rigorous results using floating-point arithmetic. *Acta Numerica*, 19, 287–449.
- **Helmholtz, H. von (1863).** *On the Sensations of Tone as a Physiological Basis for the Theory of Music*; **Plomp, R., & Levelt, W. J. M. (1965).** Tonal consonance and critical bandwidth. *J. Acoust. Soc. Am.*, 38(4), 548–560.
- **Canolty, R. T., & Knight, R. T. (2010).** The functional role of cross-frequency coupling. *Trends Cogn. Sci.*, 14(11), 506–515; **Klimesch, W. (2013).** An algorithm for the EEG frequency architecture of consciousness and brain body coupling. *Front. Hum. Neurosci.*, 7, 766.
- **Raichle, M. E. (2015).** The brain's default mode network. *Annu. Rev. Neurosci.*, 38, 433–447; **Deco, G., Jirsa, V. K., & McIntosh, A. R. (2011).** Emerging concepts for the dynamical organization of resting-state activity in the brain. *Nat. Rev. Neurosci.*, 12(1), 43–56.
- **Farhi, E., & Gutmann, S. (1998).** Quantum computation and decision trees. *Phys. Rev. A*, 58(2), 915–928; **Kraichnan, R. H. (1967).** Inertial ranges in two-dimensional turbulence. *Phys. Fluids*, 10(7), 1417–1423.
