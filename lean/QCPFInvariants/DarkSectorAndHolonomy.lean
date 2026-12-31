-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib).
-- Formalizes Flatt SU(2) -> SO(3) Hopf dark-sector erasure, non-Abelian Cayley holonomy, and Jia cone bound.

import SU2CayleyNorm

namespace QCPF.DarkSectorAndHolonomy

open QCPF.SU2CayleyNorm

structure Vec3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

private theorem vec3_eq {a b : Vec3}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; dsimp at *; subst hx hy hz; rfl

private theorem quat_eq {a b : Quat}
    (hw : a.w = b.w) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; dsimp at *; subst hw hx hy hz; rfl

def qneg (q : Quat) : Quat := { w := -q.w, x := -q.x, y := -q.y, z := -q.z }
def qsub (a b : Quat) : Quat := { w := a.w - b.w, x := a.x - b.x, y := a.y - b.y, z := a.z - b.z }
def spinHalfChar (q : Quat) : Int := 2 * q.w

def hopfZ (q : Quat) : Vec3 :=
  { x := 2 * (q.x * q.z + q.w * q.y)
    y := 2 * (q.y * q.z - q.w * q.x)
    z := q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z }

def normSq3 (v : Vec3) : Int := v.x * v.x + v.y * v.y + v.z * v.z

private theorem mul_two (a : Int) : 2 * a = a + a := by omega
private theorem mul_eight (a : Int) : 8 * a = a + a + a + a + a + a + a + a := by omega

/-- Exact Hopf S^3 -> S^2 projection norm law: ||pi_z(q)||^2 = ||q||^4. -/
theorem hopfZ_normSq_exact (q : Quat) :
    normSq3 (hopfZ q) = normSq q * normSq q := by
  unfold normSq3 hopfZ normSq
  simp only [mul_two]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- Flatt Dark-Sector Theorem (Part 1): S^2 quotient erases Z_2 spinor sign while j=1/2 character is odd. -/
theorem hopfZ_erases_z2_sign (q : Quat) :
    hopfZ (qneg q) = hopfZ q ∧ spinHalfChar (qneg q) = -spinHalfChar q := by
  constructor
  · unfold hopfZ qneg; dsimp only
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · unfold spinHalfChar qneg; dsimp only; omega

/-- Flatt Dark-Sector Theorem (Part 2): S^2 quotient erases every right U(1) carrier/fiber rotor f(t). -/
theorem hopfZ_erases_right_u1_fiber (q : Quat) (t : Int) :
    let s := (1 + t * t) * (1 + t * t)
    let h := hopfZ q
    hopfZ (qmul q (fiberNum t)) = { x := s * h.x, y := s * h.y, z := s * h.z } := by
  dsimp only
  apply vec3_eq <;>
  · unfold hopfZ qmul fiberNum; dsimp only
    simp only [mul_two, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega

/-- Non-Abelian SU(2) Cayley commutator witness for Chuklanov de-quantization audit: [R_x(a), R_y(b)] != 0. -/
theorem cayley_xy_commutator (a b : Int) :
    qsub (qmul (cayleyNum a 0 0) (cayleyNum 0 b 0))
         (qmul (cayleyNum 0 b 0) (cayleyNum a 0 0)) =
      { w := 0, x := 0, y := 0, z := 8 * (a * b) } := by
  apply quat_eq <;>
  · unfold qsub qmul cayleyNum; dsimp only
    simp only [mul_two, mul_eight, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega

/-- Return != Erasure: closed rectangular SU(2) Cayley loop leaves non-identity holonomy. -/
theorem closed_loop_return_ne_erasure :
    qmul (cayleyNum (-1) 0 0)
      (qmul (cayleyNum 0 (-1) 0)
        (qmul (cayleyNum 1 0 0) (cayleyNum 0 1 0))) ≠
      { w := 16, x := 0, y := 0, z := 0 } := by
  decide

/-- Jia saddle-escape step-angle cone: clamping ||w||^2 <= 1 guarantees cos(theta/2) >= 0
    (i.e. SO(3) rotation |theta| <= pi, keeping Cayley rotors on the positive-scalar hemisphere). -/
theorem jia_cone_half_pi_safe (w2_num w2_den : Int)
    (hpos : 0 ≤ w2_num) (hden : 0 < w2_den) (hclamp : w2_num ≤ w2_den) :
    0 ≤ w2_den - w2_num ∧
    w2_den ≤ w2_den + w2_num ∧
    0 < w2_den + w2_num ∧
    (∀ wx wy wz : Int, wx * wx + wy * wy + wz * wz ≤ 1 → 0 ≤ (cayleyNum wx wy wz).w) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro wx wy wz hle
  unfold cayleyNum
  dsimp only
  omega

-- Concrete anti-vacuity witnesses
example : spinHalfChar { w := 3, x := 1, y := 2, z := 0 } ≠
    spinHalfChar (qneg { w := 3, x := 1, y := 2, z := 0 }) := by decide
example : qsub (qmul (cayleyNum 2 0 0) (cayleyNum 0 3 0))
    (qmul (cayleyNum 0 3 0) (cayleyNum 2 0 0)) = { w := 0, x := 0, y := 0, z := 48 } := by decide

end QCPF.DarkSectorAndHolonomy
