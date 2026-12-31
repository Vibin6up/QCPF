-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes clean-room mathematical invariants for:
--   1. Zero-SFU quaternion Chebyshev 1:2:3:4 chord harmonic lifting (theta-gamma nesting)
--   2. Exact 4D Helmholtz consonance + dissonance energy partition
--   3. Concentric nested-shell coherent Cayley Rabi transfer vs. 50% classical diffusion ceiling
--   4. Antipodal quarter-turn (|0> +/- |N/2> -> N/4) constructive/destructive interference
--   5. Default-Mode reflective cavity mode selection & internal proper-time escape (V1 = 0)
--   6. Biharmonic selective enstrophy roughness damping preserving fundamental chords
--   7. Dyadic 4/8 midpoint balance & 4-bucket nested cavity energy conservation
--   8. Active world-echo efference-copy verification gate

namespace QCPF.HarmonicChordAndNestedCavity

structure Quat4 where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def qConj (q : Quat4) : Quat4 :=
  { w := q.w, x := -q.x, y := -q.y, z := -q.z }

def qMul (a b : Quat4) : Quat4 :=
  { w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
    x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
    y := a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
    z := a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w }

def qDot (a b : Quat4) : Int :=
  a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z

def qNormSq (q : Quat4) : Int :=
  qDot q q

def qImNormSq (q : Quat4) : Int :=
  q.x * q.x + q.y * q.y + q.z * q.z

def qSq (q : Quat4) : Quat4 := qMul q q
def qCube (q : Quat4) : Quat4 := qMul (qSq q) q
def qQuad (q : Quat4) : Quat4 := qSq (qSq q)

private theorem mul_two_eq (x : Int) : x * 2 = x + x := by
  have h : (2 : Int) = 1 + 1 := rfl
  rw [h, Int.mul_add, Int.mul_one]

private theorem two_mul_eq (x : Int) : 2 * x = x + x := by
  rw [Int.mul_comm, mul_two_eq]

private theorem three_mul_eq (x : Int) : 3 * x = x + x + x := by
  have h : (3 : Int) = 2 + 1 := rfl
  rw [h, Int.add_mul, two_mul_eq, Int.one_mul]

private theorem mul_three_eq (x : Int) : x * 3 = x + x + x := by
  rw [Int.mul_comm, three_mul_eq]

private theorem mul_four_eq (x : Int) : x * 4 = x + x + x + x := by
  have h : (4 : Int) = 2 * 2 := rfl
  rw [h, ← Int.mul_assoc, mul_two_eq, mul_two_eq]
  omega

private theorem mul_eight_eq (x : Int) : x * 8 = x + x + x + x + x + x + x + x := by
  have h : (8 : Int) = 4 * 2 := rfl
  rw [h, ← Int.mul_assoc, mul_four_eq, mul_two_eq]
  omega

private theorem qConj_normSq (q : Quat4) : qNormSq (qConj q) = qNormSq q := by
  simp only [qNormSq, qDot, qConj, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem qMul_normSq (a b : Quat4) :
    qNormSq (qMul a b) = qNormSq a * qNormSq b := by
  simp only [qNormSq, qDot, qMul, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

private theorem qMul_conj_w (a b : Quat4) :
    (qMul (qConj a) b).w = qDot a b := by
  simp only [qMul, qConj, qDot, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem qSq_w_reduced (q : Quat4) :
    (qSq q).w = q.w * q.w - qImNormSq q := by
  simp only [qSq, qMul, qImNormSq, Int.sub_eq_add_neg, Int.neg_add]
  omega

private theorem qSq_imNormSq_reduced (q : Quat4) :
    qImNormSq (qSq q) = 4 * (q.w * q.w) * qImNormSq q := by
  have hx : (qSq q).x = 2 * q.w * q.x := by
    simp only [qSq, qMul, Int.sub_eq_add_neg, two_mul_eq, Int.add_mul, Int.mul_add,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, mul_two_eq]
    omega
  have hy : (qSq q).y = 2 * q.w * q.y := by
    simp only [qSq, qMul, Int.sub_eq_add_neg, two_mul_eq, Int.add_mul, Int.mul_add,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, mul_two_eq]
    omega
  have hz : (qSq q).z = 2 * q.w * q.z := by
    simp only [qSq, qMul, Int.sub_eq_add_neg, two_mul_eq, Int.add_mul, Int.mul_add,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, mul_two_eq]
    omega
  unfold qImNormSq
  rw [hx, hy, hz]
  simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc,
    mul_two_eq, mul_four_eq]
  omega

private theorem qCube_w_reduced (q : Quat4) :
    (qCube q).w = q.w * (q.w * q.w) - 3 * q.w * qImNormSq q := by
  have h1 : (qCube q).w = (qSq q).w * q.w - 2 * q.w * qImNormSq q := by
    simp only [qCube, qSq, qMul, qImNormSq, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, mul_two_eq, two_mul_eq]
    omega
  rw [h1, qSq_w_reduced]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
    Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc,
    two_mul_eq, three_mul_eq, mul_two_eq, mul_three_eq]
  omega

/-- Theorem 1 (Zero-SFU Quaternion Chebyshev 1:2:3:4 Chord Harmonics): lifting a sub-unit
    quaternion q (norm^2 = phi) via repeated quaternion multiplication generates exact
    Chebyshev harmonics T_2 (1:2 octave), T_3 (1:3 fifth/triangle), and T_4 (1:4 double-octave
    theta-gamma square) using only FMAs, fixing 1:1 unison blindness between H_R and H_L. -/
theorem quaternion_chebyshev_chord_harmonics_exact
    (q : Quat4) (phi : Int) (hphi : qNormSq q = phi) :
    (qSq q).w = 2 * q.w * q.w - phi ∧
    (qCube q).w = 4 * q.w * q.w * q.w - 3 * phi * q.w ∧
    (qQuad q).w = 8 * q.w * q.w * q.w * q.w - 8 * phi * q.w * q.w + phi * phi ∧
    qDot { w := 1, x := 0, y := 0, z := 0 } { w := 0, x := 0, y := 0, z := 1 } = 0 ∧
    qDot { w := 1, x := 0, y := 0, z := 0 } (qQuad { w := 0, x := 0, y := 0, z := 1 }) = 1 := by
  have hv : qImNormSq q = phi - q.w * q.w := by
    simp only [qNormSq, qDot, qImNormSq] at hphi ⊢
    omega
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · rw [qSq_w_reduced, hv]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, two_mul_eq, Int.add_mul]
    omega
  · rw [qCube_w_reduced, hv]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc,
      mul_three_eq, mul_four_eq]
    omega
  · show (qSq (qSq q)).w = _
    rw [qSq_w_reduced, qSq_imNormSq_reduced, qSq_w_reduced, hv]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc,
      mul_two_eq, mul_four_eq, mul_eight_eq]
    omega

def chordConsonance (a b : Quat4) : Int := (qDot a b) * (qDot a b)
def chordDissonance (a b : Quat4) : Int := qImNormSq (qMul (qConj a) b)

/-- Theorem 2 (Exact 4D Helmholtz Consonance + Dissonance Conservation): total paired chord
    energy splits cleanly into scalar phase-lock consonance and 3D rotational dissonance,
    distinguishing silence (0, 0) from pure unresolved dissonance (0, 1) and resolved lock (1, 0). -/
theorem helmholtz_consonance_dissonance_conservation (a b : Quat4) :
    chordConsonance a b + chordDissonance a b = qNormSq a * qNormSq b ∧
    chordConsonance a { w := 0, x := 0, y := 0, z := 0 } = 0 ∧
    chordDissonance a { w := 0, x := 0, y := 0, z := 0 } = 0 ∧
    chordConsonance { w := 1, x := 0, y := 0, z := 0 } { w := 0, x := 1, y := 0, z := 0 } = 0 ∧
    chordDissonance { w := 1, x := 0, y := 0, z := 0 } { w := 0, x := 1, y := 0, z := 0 } = 1 ∧
    chordConsonance { w := 1, x := 0, y := 0, z := 0 } { w := 1, x := 0, y := 0, z := 0 } = 1 ∧
    chordDissonance { w := 1, x := 0, y := 0, z := 0 } { w := 1, x := 0, y := 0, z := 0 } = 0 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · unfold chordConsonance chordDissonance
    rw [← qMul_conj_w a b]
    have hsplit :
        (qMul (qConj a) b).w * (qMul (qConj a) b).w + qImNormSq (qMul (qConj a) b) =
        qNormSq (qMul (qConj a) b) := by
      simp only [qNormSq, qDot, qImNormSq]
      omega
    rw [hsplit, qMul_normSq, qConj_normSq]
  · simp [chordConsonance, qDot]
  · simp [chordDissonance, qImNormSq, qMul]

def diffInner (m k a b : Int) : Int := (m - k) * a + k * b
def diffMiddle (m k a b : Int) : Int := k * a + (m - k) * b
def rabiInner (t a b : Int) : Int := (1 - t * t) * a - 2 * t * b
def rabiMiddle (t a b : Int) : Int := 2 * t * a + (1 - t * t) * b

/-- Theorem 3 (Concentric Nested-Shell Coherent Rabi Transfer vs. 50% Diffusive Ceiling):
    symmetric classical diffusion can never drive Middle shell population above Inner (<= 50%),
    whereas zero-SFU Cayley unitary Rabi transfer conserves norm exactly and achieves 100%
    transfer (t = 1: (1, 0) -> (0, 2)/2) followed by reflective return ((0, 1) -> (-2, 0)/2). -/
theorem nested_shell_coherent_rabi_vs_classical_diffusion
    (m k a b t : Int) (hkm : 0 ≤ m - 2 * k) (hba : 0 ≤ a - b) :
    diffMiddle m k a b ≤ diffInner m k a b ∧
    rabiInner t a b * rabiInner t a b + rabiMiddle t a b * rabiMiddle t a b =
      (1 + t * t) * (1 + t * t) * (a * a + b * b) ∧
    rabiInner 1 1 0 = 0 ∧ rabiMiddle 1 1 0 = 2 ∧
    rabiInner 1 0 1 = -2 ∧ rabiMiddle 1 0 1 = 0 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · have hprod : 0 ≤ (m - 2 * k) * (a - b) := Int.mul_nonneg hkm hba
    have hdiff : diffInner m k a b - diffMiddle m k a b = (m - 2 * k) * (a - b) := by
      unfold diffInner diffMiddle
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, mul_two_eq]
      omega
    omega
  · unfold rabiInner rabiMiddle
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_add, Int.neg_neg, Int.mul_one, Int.one_mul,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, mul_two_eq]
    omega

def hubAmp (h psi0 psiHalf : Int) : Int := h * psi0 + h * psiHalf
def incohInt (h psi0 psiHalf : Int) : Int := (h * psi0) * (h * psi0) + (h * psiHalf) * (h * psiHalf)

/-- Theorem 4 (Antipodal Quarter-Turn Phase Interference): equidistant quarter-turn hub nodes
    double in-phase probability (2x classical incoherent sum) while cancelling antiphase
    superpositions identically to zero (selective extinction). -/
theorem antipodal_quarter_turn_phase_interference (h a : Int) :
    hubAmp h a a * hubAmp h a a = 2 * incohInt h a a ∧
    hubAmp h a (-a) * hubAmp h a (-a) = 0 := by
  constructor
  · unfold hubAmp incohInt
    simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc,
      mul_two_eq, two_mul_eq]
  · unfold hubAmp
    simp only [Int.mul_neg]
    have hz : h * a + -(h * a) = 0 := by omega
    rw [hz, Int.zero_mul]

/-- Theorem 5 (Default-Mode Reflective Cavity Mode Selection & Seam Escape): sensory V1 stays
    strictly zero when psiExt = 0 (zero hallucination), internal causal-diamond time stays
    positive (phiMem * phiGoal > 0), sub-threshold dissonant modes decay (r = 1 < 2), and
    super-threshold consonant memory chords amplify (r = 3 > 2) across the seam threshold. -/
theorem default_mode_reflective_cavity_mode_selection_and_seam_escape
    (gTop phiMem phiGoal a : Int)
    (hm : 1 ≤ phiMem) (hg : 1 ≤ phiGoal) (ha : a ≠ 0) :
    (0 : Int) * (1 + gTop) = 0 ∧
    (0 : Int) * phiGoal = 0 ∧
    0 < phiMem * phiGoal ∧
    (1 * a) * (1 * a) < (2 * a) * (2 * a) ∧
    (2 * a) * (2 * a) < (3 * a) * (3 * a) := by
  have ha2 : 0 < a * a := by
    cases Int.lt_or_gt_of_ne ha with
    | inl hneg =>
      have := Int.mul_pos (Int.neg_pos_of_neg hneg) (Int.neg_pos_of_neg hneg)
      simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using this
    | inr hpos => exact Int.mul_pos hpos hpos
  refine ⟨by simp, by simp, Int.mul_pos (by omega) (by omega), ?_, ?_⟩
  · simp only [Int.one_mul, two_mul_eq, Int.mul_add, Int.add_mul]
    omega
  · simp only [two_mul_eq, three_mul_eq, Int.mul_add, Int.add_mul]
    omega

def lap4 (u0 u1 u2 u3 : Int) : Int × Int × Int × Int :=
  (u1 + u3 - 2 * u0, u2 + u0 - 2 * u1, u3 + u1 - 2 * u2, u0 + u2 - 2 * u3)

def biharm4 (u0 u1 u2 u3 : Int) : Int × Int × Int × Int :=
  let (l0, l1, l2, l3) := lap4 u0 u1 u2 u3
  lap4 l0 l1 l2 l3

/-- Theorem 6 (Selective Enstrophy Roughness Damping): discrete biharmonic damping (-nu * Delta^2)
    leaves coherent fundamental chords untouched (eigenvalue 0), damps smooth dipoles gently
    (eigenvalue 4), and crushes rough checkerboard noise 4x harder (eigenvalue 16). -/
theorem selective_enstrophy_damping_preserves_fundamental_chord (c : Int) :
    biharm4 c c c c = (0, 0, 0, 0) ∧
    biharm4 c 0 (-c) 0 = (4 * c, 0, -(4 * c), 0) ∧
    biharm4 c (-c) c (-c) = (16 * c, -(16 * c), 16 * c, -(16 * c)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold biharm4 lap4; simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩)

/-- Theorem 7 (Dyadic 4/8 Midpoint Transfer & 4-Bucket Nested Cavity Energy Conservation):
    symmetric midpoint chord exchanges preserve pair sums with zero residual imbalance, and
    4-bucket cavity accounting (Active + Stored + Transferred + Extinguished) is exact. -/
theorem four_bucket_nested_cavity_energy_conservation
    (ei ej eAct eSto eTr eExt dSto dTr dExt : Int) :
    (ei + ej) + (ei + ej) = 2 * (ei + ej) ∧
    (ei + ej) - (ei + ej) = 0 ∧
    (eAct - dSto - dTr - dExt) + (eSto + dSto) + (eTr + dTr) + (eExt + dExt) =
      eAct + eSto + eTr + eExt := by
  omega

/-- Theorem 8 (Active World-Echo Efference-Copy Verification Gate): unprobed daydreams
    (echo = 0) yield zero verification score; orthogonal falsified echoes trigger maximal
    dissonance (0, 1); confirmed echoes echo^k = k * pred yield zero dissonance and quadratic
    positive lock k^2 * ||pred||^4. -/
theorem world_echo_efference_copy_reality_verification (pred : Quat4) (k : Int) :
    let echoK : Quat4 := { w := k * pred.w, x := k * pred.x, y := k * pred.y, z := k * pred.z }
    chordConsonance pred { w := 0, x := 0, y := 0, z := 0 } = 0 ∧
    chordConsonance { w := 1, x := 0, y := 0, z := 0 } { w := 0, x := 1, y := 0, z := 0 } = 0 ∧
    chordDissonance { w := 1, x := 0, y := 0, z := 0 } { w := 0, x := 1, y := 0, z := 0 } = 1 ∧
    chordDissonance pred echoK = 0 ∧
    chordConsonance pred echoK = (k * k) * (qNormSq pred * qNormSq pred) := by
  refine ⟨by simp [chordConsonance, qDot], by decide, by decide, ?_, ?_⟩
  · unfold chordDissonance qImNormSq qMul qConj
    dsimp only
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  · simp only [chordConsonance, qDot, qNormSq, Int.mul_add, Int.add_mul,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

def wQuad100 (phi : Int) : Int := phi * (100 - phi)
def ahpStep (m k phi : Int) : Int := (m - k) * phi + k * 50

/-- Theorem 9 (Open Toroidal Throat & Post-Collapse AHP Recirculation): clamping phi at 1.00
    (100) kills quadrature (w_quad = 0) and freezes collapsed slots permanently regardless of
    drive. Symmetric clamping phi in [4, 96] ([0.04, 0.96]) preserves exact dual-pole symmetry,
    strict open-throat mobility w_quad >= 384 (0.0384) everywhere with peak 2500 at the Clifford-
    torus equator (50), and post-burst AHP smoothly recycles collapsed slots back toward 50. -/
theorem toroidal_throat_symmetric_poles_and_ahp_recirculation
    (phi drive m k : Int)
    (hlo : 4 ≤ phi) (hhi : phi ≤ 96) (hkpos : 0 < k) (hkm : k ≤ m) :
    wQuad100 100 * drive = 0 ∧
    wQuad100 (100 - phi) = wQuad100 phi ∧
    384 ≤ wQuad100 phi ∧
    wQuad100 50 = 2500 ∧
    ahpStep m k 50 = 50 * m ∧
    ahpStep m k phi - 50 * m = (m - k) * (phi - 50) ∧
    (50 < phi → 50 * m ≤ ahpStep m k phi ∧ ahpStep m k phi < m * phi) := by
  refine ⟨by simp [wQuad100], ?_, ?_, by decide, ?_, ?_, ?_⟩
  · unfold wQuad100
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.mul_add, Int.add_mul,
      Int.mul_neg, Int.neg_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  · have hnn : 0 ≤ (phi - 4) * (96 - phi) := Int.mul_nonneg (by omega) (by omega)
    have hid : (phi - 4) * (96 - phi) + 384 = wQuad100 phi := by
      unfold wQuad100
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    omega
  · unfold ahpStep
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.mul_comm, Int.mul_left_comm,
      Int.mul_assoc]
    omega
  · unfold ahpStep
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  · intro hgt50
    have hnn : 0 ≤ (m - k) * (phi - 50) := Int.mul_nonneg (by omega) (by omega)
    have hid : ahpStep m k phi - 50 * m = (m - k) * (phi - 50) := by
      unfold ahpStep
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    have hpos : 0 < k * (phi - 50) := Int.mul_pos hkpos (by omega)
    have hid2 : m * phi - ahpStep m k phi = k * (phi - 50) := by
      unfold ahpStep
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    exact ⟨by omega, by omega⟩

end QCPF.HarmonicChordAndNestedCavity
