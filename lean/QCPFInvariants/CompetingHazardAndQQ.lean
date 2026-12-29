-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib).
-- Formalizes 3-channel GKSL competing-hazard collapse, rational survival bounds, and sub-unit Luders QQ == 0.

namespace Holofield.CompetingHazardAndQQ

/-- Positive abstention floor g0 > 0 eliminates 0/0 singularities in Cem Say 2QCFA ratios. -/
theorem hazard_denom_positive (a b g0 : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 < g0) :
    a + b + g0 ≥ g0 ∧ 0 < a + b + g0 := by
  omega

/-- Exact 3-channel simplex conservation, non-negativity, and schedule-invariant Born odds ratio. -/
theorem hazard_three_channel_simplex (a b g0 s_num s_den : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 < g0) (hs0 : 0 ≤ s_num) (hs1 : s_num ≤ s_den) :
    let q_acc := a * (s_den - s_num)
    let q_rej := b * (s_den - s_num)
    let p_abs := g0 * s_den + (a + b) * s_num
    q_acc + q_rej + p_abs = (a + b + g0) * s_den ∧
    0 ≤ q_acc ∧ 0 ≤ q_rej ∧ 0 ≤ p_abs ∧
    q_acc * b = q_rej * a := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  · exact Int.mul_nonneg ha (by omega)
  · exact Int.mul_nonneg hb (by omega)
  · have h1 : 0 ≤ g0 * s_den := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (a + b) * s_num := Int.mul_nonneg (by omega) hs0
    omega
  · simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

/-- Zero-SFU reciprocal cubic survival sub-step S_1(u) = 6 / (6 + 6u + 3u^2 + u^3) lies strictly in (0, 1]. -/
theorem rational_cubic_survival_bounded (u_num u_den : Nat) (hden : u_den > 0) :
    let n := 6 * u_den * u_den * u_den
    let d := n + 6 * u_num * u_den * u_den + 3 * u_num * u_num * u_den + u_num * u_num * u_num
    0 < n ∧ n ≤ d := by
  dsimp only
  have h6 : 0 < 6 * u_den := Nat.mul_pos (by decide) hden
  have h62 : 0 < 6 * u_den * u_den := Nat.mul_pos h6 hden
  have hd3 : 0 < 6 * u_den * u_den * u_den := Nat.mul_pos h62 hden
  omega

structure Cpx where
  re : Int
  im : Int
deriving DecidableEq, Repr

def cNormSq (z : Cpx) : Int := z.re * z.re + z.im * z.im

def cInner2 (a0 a1 b0 b1 : Cpx) : Cpx :=
  { re := (a0.re * b0.re + a0.im * b0.im) + (a1.re * b1.re + a1.im * b1.im)
    im := (a0.re * b0.im - a0.im * b0.re) + (a1.re * b1.im - a1.im * b1.re) }

def ortho0 (a1 : Cpx) : Cpx := { re := -a1.re, im := a1.im }
def ortho1 (a0 : Cpx) : Cpx := { re := a0.re, im := -a0.im }

private theorem cross_overlap_sym_1 (u0 u1 v0 v1 : Cpx) :
    cNormSq (cInner2 (ortho0 v1) (ortho1 v0) u0 u1) =
      cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0)) := by
  dsimp only [cNormSq, cInner2, ortho0, ortho1]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega

private theorem cross_overlap_sym_2 (u0 u1 v0 v1 : Cpx) :
    cNormSq (cInner2 (ortho0 u1) (ortho1 u0) v0 v1) =
      cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0)) := by
  dsimp only [cNormSq, cInner2, ortho0, ortho1]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega

private theorem cross_overlap_sym_3 (u0 u1 v0 v1 : Cpx) :
    cNormSq (cInner2 u0 u1 (ortho0 v1) (ortho1 v0)) =
      cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0)) := by
  dsimp only [cNormSq, cInner2, ortho0, ortho1]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega

private theorem parseval_ortho_2d (u0 u1 p0 p1 : Cpx) :
    cNormSq (cInner2 u0 u1 p0 p1) + cNormSq (cInner2 (ortho0 u1) (ortho1 u0) p0 p1) =
      (cNormSq u0 + cNormSq u1) * (cNormSq p0 + cNormSq p1) := by
  dsimp only [cNormSq, cInner2, ortho0, ortho1]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega

/-- Universal Wang-Busemeyer QQ == 0 equality on arbitrary sub-unit C^2 Pauli-Madelung spinors. -/
theorem luders_subunit_qq_zero (u0 u1 v0 v1 p0 p1 : Cpx) :
    let nu := cNormSq u0 + cNormSq u1
    let nv := cNormSq v0 + cNormSq v1
    let ay_bn := nv * cNormSq (cInner2 (ortho0 v1) (ortho1 v0) u0 u1) * cNormSq (cInner2 u0 u1 p0 p1)
    let an_by := nv * cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0)) * cNormSq (cInner2 (ortho0 u1) (ortho1 u0) p0 p1)
    let by_an := nu * cNormSq (cInner2 (ortho0 u1) (ortho1 u0) v0 v1) * cNormSq (cInner2 v0 v1 p0 p1)
    let bn_ay := nu * cNormSq (cInner2 u0 u1 (ortho0 v1) (ortho1 v0)) * cNormSq (cInner2 (ortho0 v1) (ortho1 v0) p0 p1)
    (ay_bn + an_by) - (by_an + bn_ay) = 0 := by
  dsimp only
  rw [cross_overlap_sym_1 u0 u1 v0 v1, cross_overlap_sym_2 u0 u1 v0 v1, cross_overlap_sym_3 u0 u1 v0 v1]
  have h1 : (cNormSq v0 + cNormSq v1) * cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0)) * cNormSq (cInner2 u0 u1 p0 p1) +
      (cNormSq v0 + cNormSq v1) * cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0)) * cNormSq (cInner2 (ortho0 u1) (ortho1 u0) p0 p1) =
      ((cNormSq v0 + cNormSq v1) * cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0))) *
        (cNormSq (cInner2 u0 u1 p0 p1) + cNormSq (cInner2 (ortho0 u1) (ortho1 u0) p0 p1)) := by
    rw [Int.mul_add]
  have h2 : (cNormSq u0 + cNormSq u1) * cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0)) * cNormSq (cInner2 v0 v1 p0 p1) +
      (cNormSq u0 + cNormSq u1) * cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0)) * cNormSq (cInner2 (ortho0 v1) (ortho1 v0) p0 p1) =
      ((cNormSq u0 + cNormSq u1) * cNormSq (cInner2 v0 v1 (ortho0 u1) (ortho1 u0))) *
        (cNormSq (cInner2 v0 v1 p0 p1) + cNormSq (cInner2 (ortho0 v1) (ortho1 v0) p0 p1)) := by
    rw [Int.mul_add]
  rw [h1, h2, parseval_ortho_2d u0 u1 p0 p1, parseval_ortho_2d v0 v1 p0 p1]
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- Non-vacuity witness: non-commuting projectors produce P(A_y, B_n) != P(B_n, A_y) even while QQ == 0. -/
theorem luders_cue_order_asymmetry_witness :
    let u0 : Cpx := { re := 1, im := 0 }
    let u1 : Cpx := { re := 0, im := 0 }
    let v0 : Cpx := { re := 1, im := 0 }
    let v1 : Cpx := { re := 1, im := 0 }
    let p0 : Cpx := { re := 1, im := 0 }
    let p1 : Cpx := { re := 0, im := 0 }
    let nu := cNormSq u0 + cNormSq u1
    let nv := cNormSq v0 + cNormSq v1
    let ay_bn := nv * cNormSq (cInner2 (ortho0 v1) (ortho1 v0) u0 u1) * cNormSq (cInner2 u0 u1 p0 p1)
    let bn_ay := nu * cNormSq (cInner2 u0 u1 (ortho0 v1) (ortho1 v0)) * cNormSq (cInner2 (ortho0 v1) (ortho1 v0) p0 p1)
    ay_bn ≠ bn_ay := by
  decide

end Holofield.CompetingHazardAndQQ
