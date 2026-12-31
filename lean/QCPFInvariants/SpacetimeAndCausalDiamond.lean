-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes pure-integer 16-blade Spacetime Algebra Cl(1,3) & 8-D Cl+(1,3) spinors (I^2 = -1
-- with zero postulated sqrt(-1)) and causal-diamond conformal volume / pinch curvature laws.

namespace QCPF.SpacetimeAndCausalDiamond

def countSwaps (a b : Nat) : Nat :=
  (if (a / 2) % 2 == 1 && b % 2 == 1 then 1 else 0) +
  (if (a / 4) % 2 == 1 && b % 2 == 1 then 1 else 0) +
  (if (a / 4) % 2 == 1 && (b / 2) % 2 == 1 then 1 else 0) +
  (if (a / 8) % 2 == 1 && b % 2 == 1 then 1 else 0) +
  (if (a / 8) % 2 == 1 && (b / 2) % 2 == 1 then 1 else 0) +
  (if (a / 8) % 2 == 1 && (b / 4) % 2 == 1 then 1 else 0)

def metricNegCount (a b : Nat) : Nat :=
  (if (a / 2) % 2 == 1 && (b / 2) % 2 == 1 then 1 else 0) +
  (if (a / 4) % 2 == 1 && (b / 4) % 2 == 1 then 1 else 0) +
  (if (a / 8) % 2 == 1 && (b / 8) % 2 == 1 then 1 else 0)

def bladeSign (a b : Nat) : Int :=
  if (countSwaps a b + metricNegCount a b) % 2 == 0 then 1 else -1

def bladeXor (a b : Nat) : Nat :=
  (if (a % 2) != (b % 2) then 1 else 0) +
  (if ((a / 2) % 2) != ((b / 2) % 2) then 2 else 0) +
  (if ((a / 4) % 2) != ((b / 4) % 2) then 4 else 0) +
  (if ((a / 8) % 2) != ((b / 8) % 2) then 8 else 0)

def bladeProd (a b : Nat) : Int × Nat := (bladeSign a b, bladeXor a b)

/-- Product of three signed blades (s1, m1) * (s2, m2) * (s3, m3); note sigma_k = gamma_k gamma_0 = (-1, 1 + 2^k). -/
def signedBladeProd3 (s1 : Int) (m1 : Nat) (s2 : Int) (m2 : Nat) (s3 : Int) (m3 : Nat) : Int × Nat :=
  let p12 := bladeProd m1 m2
  let p123 := bladeProd p12.2 m3
  (s1 * s2 * s3 * p12.1 * p123.1, p123.2)

/-- Exact Cl(1,3) Clifford generator relations over pure integers:
    gamma_0^2 = +1, gamma_1..3^2 = -1, and distinct generators anticommute. -/
theorem sta_gamma_clifford_relations :
    bladeProd 1 1 = (1, 0) ∧
    bladeProd 2 2 = (-1, 0) ∧
    bladeProd 4 4 = (-1, 0) ∧
    bladeProd 8 8 = (-1, 0) ∧
    (∀ i ∈ [1, 2, 4, 8], ∀ j ∈ [1, 2, 4, 8], i ≠ j →
      (bladeProd i j).2 = (bladeProd j i).2 ∧ (bladeProd i j).1 + (bladeProd j i).1 = 0) := by
  decide

/-- The 3+1D volume pseudoscalar I = gamma_0 gamma_1 gamma_2 gamma_3 (mask 15) satisfies I^2 = -1
    purely from real spacetime geometry (zero ad-hoc sqrt(-1)), and relative spatial vectors
    sigma_k = gamma_k gamma_0 = -e_{0k} satisfy sigma_k^2 = +1 and sigma_1 sigma_2 sigma_3 = +I. -/
theorem sta_pseudoscalar_sq_neg_one :
    bladeProd 15 15 = (-1, 0) ∧
    bladeProd 2 1 = (-1, 3) ∧
    bladeProd 4 1 = (-1, 5) ∧
    bladeProd 8 1 = (-1, 9) ∧
    bladeProd 3 3 = (1, 0) ∧
    bladeProd 5 5 = (1, 0) ∧
    bladeProd 9 9 = (1, 0) ∧
    signedBladeProd3 (-1) 3 (-1) 5 (-1) 9 = (1, 15) := by
  decide

/-- Spatial spinor subalgebra inside Cl+(1,3) (1 scalar + 3 spatial cube bivectors).
    Note: STA bivectors B_k = I * sigma_k satisfy B_1 B_2 = -B_3 (opposite handedness to
    Hamilton quaternion i * j = +k in SU2CayleyNorm; map i = -B_1, j = -B_2, k = -B_3). -/
structure SpatialRotor where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def rotorMul (a b : SpatialRotor) : SpatialRotor :=
  { w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
    x := a.w * b.x + a.x * b.w - a.y * b.z + a.z * b.y
    y := a.w * b.y + a.x * b.z + a.y * b.w - a.z * b.x
    z := a.w * b.z - a.x * b.y + a.y * b.x + a.z * b.w }

def rotorRev (a : SpatialRotor) : SpatialRotor :=
  { w := a.w, x := -a.x, y := -a.y, z := -a.z }

def rotorNormSq (a : SpatialRotor) : Int :=
  a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z

private theorem rotor_eq {p q : SpatialRotor}
    (hw : p.w = q.w) (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; simp only at hw hx hy hz; subst hw hx hy hz; rfl

/-- In Cl+(1,3), R * ~R = (w^2 + x^2 + y^2 + z^2) * 1 and norm-squared is multiplicative. -/
theorem sta_even8_spatial_rotor_norm (a b : SpatialRotor) :
    rotorMul a (rotorRev a) = { w := rotorNormSq a, x := 0, y := 0, z := 0 } ∧
    rotorNormSq (rotorMul a b) = rotorNormSq a * rotorNormSq b := by
  constructor
  · apply rotor_eq <;>
    · unfold rotorMul rotorRev rotorNormSq
      simp only [Int.sub_eq_add_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg,
        Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      try omega
  · unfold rotorNormSq rotorMul
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega

/-- Conformal rescaling g' = Omega^2 g (Omega > 0) leaves the causal null cone g'(xi, xi) = 0
    strictly invariant, proving causal order alone cannot determine Omega. -/
theorem conformal_null_cone_blind_to_scale (omega_s dt dx dy dz : Int) (hpos : 0 < omega_s) :
    (omega_s * omega_s) * (dt * dt - dx * dx - dy * dy - dz * dz) = 0 ↔
      (dt * dt - dx * dx - dy * dy - dz * dz) = 0 := by
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl hw =>
      have hwpos : 0 < omega_s * omega_s := Int.mul_pos hpos hpos
      omega
    | inr hnull => exact hnull
  · intro hnull
    rw [hnull, Int.mul_zero]

private theorem mul_lt_mul_pos {a b c d : Nat} (h1 : a < b) (h2 : c < d) (ha : 0 < a) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h2 ha) (Nat.mul_lt_mul_of_pos_right h1 hd)

private theorem pow4_inj_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : a * a * a * a = b * b * b * b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt =>
    have h1 : a * a < b * b := mul_lt_mul_pos hlt hlt ha hb
    have h2 : (a * a) * (a * a) < (b * b) * (b * b) :=
      mul_lt_mul_pos h1 h1 (Nat.mul_pos ha ha) (Nat.mul_pos hb hb)
    simp only [Nat.mul_assoc] at h h2
    omega
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have h1 : b * b < a * a := mul_lt_mul_pos hgt hgt hb ha
      have h2 : (b * b) * (b * b) < (a * a) * (a * a) :=
        mul_lt_mul_pos h1 h1 (Nat.mul_pos hb hb) (Nat.mul_pos ha ha)
      simp only [Nat.mul_assoc] at h h2
      omega

/-- In 3+1D, calibrated causal-diamond volume transforms as V' = Omega^4 V, uniquely
    locking the conformal factor Omega > 0 whenever base volume V > 0. -/
theorem conformal_diamond_volume_locks_scale (o1 o2 vol : Nat)
    (ho1 : 0 < o1) (ho2 : 0 < o2) (hvol : 0 < vol)
    (heq : (o1 * o1 * o1 * o1) * vol = (o2 * o2 * o2 * o2) * vol) :
    o1 = o2 := by
  have h4 : o1 * o1 * o1 * o1 = o2 * o2 * o2 * o2 := Nat.eq_of_mul_eq_mul_right hvol heq
  exact pow4_inj_pos ho1 ho2 h4

def diamondVol3 (f0 f1 f2 b0 b1 b2 : Nat) : Nat :=
  f0 * b0 + f1 * b1 + f2 * b2

/-- Cognitive causal-diamond overlap vanishes on idle/empty backward cones (freezing proper time
    delta_tau_cog = 0) and strictly drops when an obstacle pinches an active path. -/
theorem causal_diamond_idle_zero_and_pinch_deficit
    (f0 f1 f2 b0 b1_open b1_blocked b2 : Nat)
    (hf1 : 0 < f1) (hpinch : b1_blocked < b1_open) :
    diamondVol3 f0 f1 f2 0 0 0 = 0 ∧
    diamondVol3 f0 f1 f2 b0 b1_blocked b2 < diamondVol3 f0 f1 f2 b0 b1_open b2 := by
  unfold diamondVol3
  constructor
  · omega
  · have hmul : f1 * b1_blocked < f1 * b1_open := Nat.mul_lt_mul_of_pos_left hpinch hf1
    omega

end QCPF.SpacetimeAndCausalDiamond
