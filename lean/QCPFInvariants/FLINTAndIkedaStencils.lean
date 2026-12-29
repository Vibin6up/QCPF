-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib).
-- Formalizes FLINT event-triggered Householder reflection involution/orthogonality and Ikeda odd-stencil symmetry.

import SU2CayleyNorm

namespace Holofield.FLINTAndIkedaStencils

open Holofield.SU2CayleyNorm

private theorem quat_eq {a b : Quat}
    (hw : a.w = b.w) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; dsimp at *; subst hw hx hy hz; rfl

def qdot (a b : Quat) : Int := a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z
def qscale (s : Int) (q : Quat) : Quat := { w := s * q.w, x := s * q.x, y := s * q.y, z := s * q.z }

def householder4 (v x : Quat) : Quat :=
  let vv := normSq v
  let vx := qdot v x
  { w := vv * x.w - 2 * vx * v.w
    x := vv * x.x - 2 * vx * v.x
    y := vv * x.y - 2 * vx * v.y
    z := vv * x.z - 2 * vx * v.z }

private theorem mul_two (a : Int) : 2 * a = a + a := by omega

/-- FLINT event Householder reflection preserves scaled Euclidean/spinor norm identically. -/
theorem householder4_normSq_preserved (v x : Quat) :
    normSq (householder4 v x) = (normSq v * normSq v) * normSq x := by
  unfold householder4 normSq qdot
  simp only [mul_two]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- Applying the same FLINT Householder event reflection twice is an exact involution. -/
theorem householder4_involution_exact (v x : Quat) :
    householder4 v (householder4 v x) = qscale (normSq v * normSq v) x := by
  apply quat_eq <;>
  · unfold householder4 qscale normSq qdot; dsimp only
    simp only [mul_two]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega

/-- Ikeda odd-stencil symmetry cancels 1st-order phase-gradient drift, whereas asymmetric even 4-tap stencil drifts. -/
theorem ikeda_odd_stencil_cancels_gradient_bias (w1 w2 : Int) :
    ((-2) * w2 + (-1) * w1 + 0 + 1 * w1 + 2 * w2 = 0) ∧
    (w1 ≠ 0 → (-1) * w1 + 0 + 1 * w1 + 2 * w1 ≠ 0) := by
  constructor
  · omega
  · intro hw; omega

-- Concrete anti-vacuity witness
example : householder4 { w := 1, x := 2, y := 0, z := 0 }
    (householder4 { w := 1, x := 2, y := 0, z := 0 } { w := 3, x := -1, y := 4, z := 2 }) =
    qscale 25 { w := 3, x := -1, y := 4, z := 2 } := by decide

end Holofield.FLINTAndIkedaStencils
