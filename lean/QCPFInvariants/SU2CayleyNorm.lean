-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes zero-SFU SU(2) Cayley-Kuramoto-Lohe and Hopf fiber norm preservation.

namespace Holofield.SU2CayleyNorm

structure Quat where
  w : Int
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def qmul (a b : Quat) : Quat :=
  { w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
    x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y
    y := a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x
    z := a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w }

def normSq (q : Quat) : Int :=
  q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

/-- Numerator of the zero-SFU SU(2) Cayley rotor (common denominator 1 + ||w||^2). -/
def cayleyNum (wx wy wz : Int) : Quat :=
  let s := wx * wx + wy * wy + wz * wz
  { w := 1 - s
    x := 2 * wx
    y := 2 * wy
    z := 2 * wz }

/-- Numerator of the right U(1) Hopf fiber Cayley rotor (common denominator 1 + t^2). -/
def fiberNum (t : Int) : Quat :=
  { w := 1 - t * t
    x := 0
    y := 0
    z := 2 * t }

/-- Euler four-square identity: quaternion multiplication preserves normSq identically. -/
theorem qmul_normSq (a b : Quat) : normSq (qmul a b) = normSq a * normSq b := by
  unfold normSq qmul
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

private theorem sq_two_mul (a : Int) : (2 * a) * (2 * a) = a * a + a * a + a * a + a * a := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

/-- Exact zero-SFU SU(2) Cayley rotor lies on unit sphere after dividing by (1 + ||w||^2). -/
theorem cayley_rotor_normSq (wx wy wz : Int) :
    normSq (cayleyNum wx wy wz) =
      (1 + (wx * wx + wy * wy + wz * wz)) * (1 + (wx * wx + wy * wy + wz * wz)) := by
  unfold normSq cayleyNum
  simp only [sq_two_mul]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- Any left Cayley step preserves the scaled unit-sphere norm identically (zero SFUs). -/
theorem cayley_step_preserves_scaled_norm (wx wy wz : Int) (q : Quat) :
    normSq (qmul (cayleyNum wx wy wz) q) =
      ((1 + (wx * wx + wy * wy + wz * wz)) * (1 + (wx * wx + wy * wy + wz * wz))) * normSq q := by
  rw [qmul_normSq, cayley_rotor_normSq]

/-- Right U(1) Hopf fiber rotor lies on unit sphere after dividing by (1 + t^2). -/
theorem hopf_fiber_normSq (t : Int) :
    normSq (fiberNum t) = (1 + t * t) * (1 + t * t) := by
  unfold normSq fiberNum
  simp only [sq_two_mul]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

-- Anti-vacuity concrete witness (wx=2, wy=3, wz=5, t=7)
example : normSq (cayleyNum 2 3 5) = 39 * 39 := by decide
example : normSq (fiberNum 7) = 50 * 50 := by decide

end Holofield.SU2CayleyNorm
