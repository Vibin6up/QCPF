-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes clean-room mathematical invariants for:
--   1. Hurwitz 8D octonion single-observer zero-blindspot norm multiplicativity & cancellation
--   2. 16D bilateral Cayley-Dickson single-observer zero-divisor blindspot vs. orthogonal partner
--   3. 16D two-view complementary fold-back exact recovery on both 8D blocks
--   4. Cross-hemisphere syndrome, 1/2-balance orthogonality & epistemic question trigger
--   5. Active motor heading reversal (+v / -v) unconfounding world drift vs. spatial gradient
--   6. Clifford-torus coprime ergodic 16-orthant coverage vs. rational chord knot lock
--   7. Asynchronous Callosum SeqLock torn-read rejection & atomic even-generation snapshot
--   8. Zero-SFU FMA unit-sphere Newton polisher quadratic contraction & no-overshoot bound
--   9. HPP/TLM 90-degree head-on unitary wave scattering, energy conservation & involution
--
-- Clean-room note: pure classical algebra (Hurwitz 1898; Moreno 1998; Biss-Christensen-
-- Dugger-Isaksen 2009 arXiv:0905.2987; Bohr 1925; Kronecker-Weyl; Linux seqlock.h;
-- Johns-Beurle 1971; Hardy-de Pazzis-Pomeau 1973/1976; Meyer 1996).
-- Zero code copied from any CC-BY-NC-SA-4.0 or patent-pending repository.

namespace QCPF.BilateralZeroDivisorAndCliffordErgodicity

structure Quat4 where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def qZero : Quat4 := { w := 0, x := 0, y := 0, z := 0 }
def qNeg (p : Quat4) : Quat4 := { w := -p.w, x := -p.x, y := -p.y, z := -p.z }
def qConj (p : Quat4) : Quat4 := { w := p.w, x := -p.x, y := -p.y, z := -p.z }
def qAdd (p q : Quat4) : Quat4 := { w := p.w + q.w, x := p.x + q.x, y := p.y + q.y, z := p.z + q.z }
def qSub (p q : Quat4) : Quat4 := { w := p.w - q.w, x := p.x - q.x, y := p.y - q.y, z := p.z - q.z }
def qScale (s : Int) (p : Quat4) : Quat4 := { w := s * p.w, x := s * p.x, y := s * p.y, z := s * p.z }
def qDot (p q : Quat4) : Int := p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z
def qNormSq (p : Quat4) : Int := p.w * p.w + p.x * p.x + p.y * p.y + p.z * p.z

def qMul (p q : Quat4) : Quat4 :=
  { w := p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
    x := p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
    y := p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
    z := p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w }

private theorem qAdd_sub_cancel (a b : Quat4) : qAdd (qSub a b) b = a := by
  cases a; cases b
  simp only [qAdd, qSub, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qAdd_comm (a b : Quat4) : qAdd a b = qAdd b a := by
  cases a; cases b
  simp only [qAdd, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qAdd_assoc (a b c : Quat4) : qAdd (qAdd a b) c = qAdd a (qAdd b c) := by
  cases a; cases b; cases c
  simp only [qAdd, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qAdd_zero_right (a : Quat4) : qAdd a qZero = a := by
  cases a
  simp only [qAdd, qZero, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qSub_zero_right (a : Quat4) : qSub a qZero = a := by
  cases a
  simp only [qSub, qZero, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qSub_self (a : Quat4) : qSub a a = qZero := by
  cases a
  simp only [qSub, qZero, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qAdd_two (a : Quat4) : qAdd a a = qScale 2 a := by
  cases a
  simp only [qAdd, qScale, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qNeg_qNeg (a : Quat4) : qNeg (qNeg a) = a := by
  cases a
  simp only [qNeg, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qConj_qConj (a : Quat4) : qConj (qConj a) = a := by
  cases a
  simp only [qConj, Quat4.mk.injEq, true_and]
  exact ⟨by omega, by omega, by omega⟩

private theorem qConj_qAdd (a b : Quat4) : qConj (qAdd a b) = qAdd (qConj a) (qConj b) := by
  cases a; cases b
  simp only [qConj, qAdd, Quat4.mk.injEq, true_and]
  exact ⟨by omega, by omega, by omega⟩

private theorem qConj_qSub (a b : Quat4) : qConj (qSub a b) = qSub (qConj a) (qConj b) := by
  cases a; cases b
  simp only [qConj, qSub, Quat4.mk.injEq, true_and]
  exact ⟨by omega, by omega, by omega⟩

private theorem qConj_qNeg (a : Quat4) : qConj (qNeg a) = qNeg (qConj a) := by
  cases a
  simp only [qConj, qNeg, Quat4.mk.injEq, Int.neg_neg, and_self]

private theorem qConj_qScale (s : Int) (a : Quat4) : qConj (qScale s a) = qScale s (qConj a) := by
  cases a
  simp only [qConj, qScale, Quat4.mk.injEq, Int.mul_neg]

private theorem qConj_qZero : qConj qZero = qZero := by
  decide

private theorem qNeg_qZero : qNeg qZero = qZero := by
  decide

private theorem qScale_zero (a : Quat4) : qScale 0 a = qZero := by
  cases a
  simp [qScale, qZero]

private theorem qScale_add_scalar (s t : Int) (a : Quat4) :
    qAdd (qScale s a) (qScale t a) = qScale (s + t) a := by
  cases a
  simp only [qAdd, qScale, Quat4.mk.injEq, Int.add_mul]

private theorem qScale_sub_scalar (s t : Int) (a : Quat4) :
    qSub (qScale s a) (qScale t a) = qScale (s - t) a := by
  cases a
  simp only [qSub, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]

private theorem qScale_qScale (s t : Int) (a : Quat4) :
    qScale s (qScale t a) = qScale (s * t) a := by
  cases a
  simp only [qScale, Quat4.mk.injEq, Int.mul_assoc]

private theorem qScale_qAdd (s : Int) (a b : Quat4) :
    qScale s (qAdd a b) = qAdd (qScale s a) (qScale s b) := by
  cases a; cases b
  simp only [qScale, qAdd, Quat4.mk.injEq, Int.mul_add]

private theorem qScale_qSub (s : Int) (a b : Quat4) :
    qScale s (qSub a b) = qSub (qScale s a) (qScale s b) := by
  cases a; cases b
  simp only [qScale, qSub, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]

private theorem qNormSq_conj (p : Quat4) : qNormSq (qConj p) = qNormSq p := by
  cases p
  simp only [qNormSq, qConj, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem qNormSq_neg (p : Quat4) : qNormSq (qNeg p) = qNormSq p := by
  cases p
  simp only [qNormSq, qNeg, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem qNormSq_add (p q : Quat4) :
    qNormSq (qAdd p q) = qNormSq p + qNormSq q + 2 * qDot p q := by
  cases p; cases q
  have h2 : ∀ a : Int, 2 * a = a + a := by intro a; omega
  simp only [qNormSq, qAdd, qDot, Int.mul_add, Int.add_mul,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, h2]
  omega

private theorem qNormSq_sub (p q : Quat4) :
    qNormSq (qSub p q) = qNormSq p + qNormSq q - 2 * qDot p q := by
  cases p; cases q
  have h2 : ∀ a : Int, 2 * a = a + a := by intro a; omega
  simp only [qNormSq, qSub, qDot, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, h2]
  omega

private theorem qDot_eq_w (p q : Quat4) : qDot p q = (qMul (qConj p) q).w := by
  cases p; cases q
  simp only [qDot, qMul, qConj, Int.sub_eq_add_neg, Int.neg_mul, Int.neg_neg]

private theorem qMul_w_comm (p q : Quat4) : (qMul p q).w = (qMul q p).w := by
  cases p; cases q
  simp only [qMul, Int.sub_eq_add_neg, Int.mul_comm]

private theorem qConj_qMul (p q : Quat4) :
    qConj (qMul p q) = qMul (qConj q) (qConj p) := by
  cases p; cases q
  simp only [qConj, qMul, Quat4.mk.injEq, Int.sub_eq_add_neg,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact ⟨trivial, by omega, by omega, by omega⟩

private theorem qMul_assoc (p q r : Quat4) :
    qMul (qMul p q) r = qMul p (qMul q r) := by
  cases p; cases q; cases r
  simp only [qMul, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qNormSq_mul (p q : Quat4) :
    qNormSq (qMul p q) = qNormSq p * qNormSq q := by
  cases p; cases q
  simp only [qNormSq, qMul, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

private theorem qMul_add_left (a b c : Quat4) :
    qMul (qAdd a b) c = qAdd (qMul a c) (qMul b c) := by
  cases a; cases b; cases c
  simp only [qMul, qAdd, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.add_mul, Int.neg_add]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qMul_add_right (a b c : Quat4) :
    qMul a (qAdd b c) = qAdd (qMul a b) (qMul a c) := by
  cases a; cases b; cases c
  simp only [qMul, qAdd, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.neg_add]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qMul_sub_left (a b c : Quat4) :
    qMul (qSub a b) c = qSub (qMul a c) (qMul b c) := by
  cases a; cases b; cases c
  simp only [qMul, qSub, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul,
    Int.neg_add, Int.neg_neg]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qMul_sub_right (a b c : Quat4) :
    qMul a (qSub b c) = qSub (qMul a b) (qMul a c) := by
  cases a; cases b; cases c
  simp only [qMul, qSub, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
    Int.neg_add, Int.neg_neg]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qMul_neg_left (a b : Quat4) : qMul (qNeg a) b = qNeg (qMul a b) := by
  cases a; cases b
  simp only [qMul, qNeg, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.neg_mul, Int.neg_add, Int.neg_neg]

private theorem qMul_neg_right (a b : Quat4) : qMul a (qNeg b) = qNeg (qMul a b) := by
  cases a; cases b
  simp only [qMul, qNeg, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.neg_neg]

private theorem qMul_scale_left (s : Int) (a b : Quat4) :
    qMul (qScale s a) b = qScale s (qMul a b) := by
  cases a; cases b
  simp only [qMul, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
    Int.mul_assoc]

private theorem qMul_scale_right (a : Quat4) (s : Int) (b : Quat4) :
    qMul a (qScale s b) = qScale s (qMul a b) := by
  cases a; cases b
  simp only [qMul, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

private theorem qMul_zero_right (a : Quat4) : qMul a qZero = qZero := by
  cases a
  simp [qMul, qZero]

private theorem qConj_mul_self (p : Quat4) :
    qMul (qConj p) p = { w := qNormSq p, x := 0, y := 0, z := 0 } := by
  cases p
  simp only [qMul, qConj, qNormSq, Quat4.mk.injEq, Int.sub_eq_add_neg,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact ⟨trivial, by omega, by omega, by omega⟩

private theorem qMul_self_conj (p : Quat4) :
    qMul p (qConj p) = { w := qNormSq p, x := 0, y := 0, z := 0 } := by
  cases p
  simp only [qMul, qConj, qNormSq, Quat4.mk.injEq, Int.sub_eq_add_neg,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact ⟨trivial, by omega, by omega, by omega⟩

private theorem qMul_scalar_left (s : Int) (q : Quat4) :
    qMul { w := s, x := 0, y := 0, z := 0 } q = qScale s q := by
  cases q
  simp [qMul, qScale]

private theorem qMul_scalar_right (q : Quat4) (s : Int) :
    qMul q { w := s, x := 0, y := 0, z := 0 } = qScale s q := by
  cases q
  simp only [qMul, qScale, Quat4.mk.injEq, Int.mul_zero, Int.zero_mul, Int.mul_comm]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qConj_mul_cancel (p q : Quat4) :
    qMul (qConj p) (qMul p q) = qScale (qNormSq p) q := by
  rw [← qMul_assoc, qConj_mul_self, qMul_scalar_left]

private theorem qMul_conj_cancel (p q : Quat4) :
    qMul (qMul q p) (qConj p) = qScale (qNormSq p) q := by
  rw [qMul_assoc, qMul_self_conj, qMul_scalar_right]

private theorem qMul_self_conj_cancel (p q : Quat4) :
    qMul p (qMul (qConj p) q) = qScale (qNormSq p) q := by
  rw [← qMul_assoc, qMul_self_conj, qMul_scalar_left]

private theorem qMul_conj_mul_cancel (p q : Quat4) :
    qMul (qMul q (qConj p)) p = qScale (qNormSq p) q := by
  rw [qMul_assoc, qConj_mul_self, qMul_scalar_right]

private theorem quat_cd_cross_dot (a b c d : Quat4) :
    qDot (qMul a c) (qMul (qConj d) b) = qDot (qMul d a) (qMul b (qConj c)) := by
  rw [qDot_eq_w, qDot_eq_w, qConj_qMul, qConj_qMul]
  rw [qMul_assoc (qConj c) (qConj a) (qMul (qConj d) b)]
  rw [qMul_w_comm (qConj c) (qMul (qConj a) (qMul (qConj d) b))]
  rw [← qMul_assoc (qConj a) (qConj d) b]
  rw [qMul_assoc (qMul (qConj a) (qConj d)) b (qConj c)]

private theorem qSub_cancel_mid (a b c : Quat4) :
    qAdd (qSub a b) (qAdd b c) = qAdd a c := by
  cases a; cases b; cases c
  simp only [qAdd, qSub, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qAdd_sub_mid (a b c : Quat4) :
    qSub (qAdd a b) (qSub b c) = qAdd a c := by
  cases a; cases b; cases c
  simp only [qAdd, qSub, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qAdd_neg_eq_sub (a b : Quat4) : qAdd a (qNeg b) = qSub a b := by
  cases a; cases b
  simp only [qAdd, qNeg, qSub, Quat4.mk.injEq, Int.sub_eq_add_neg]

private theorem qSub_neg_eq_add (a b : Quat4) : qSub a (qNeg b) = qAdd a b := by
  cases a; cases b
  simp only [qSub, qNeg, qAdd, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.neg_neg]

structure Oct8 where
  lo : Quat4
  hi : Quat4
  deriving DecidableEq, Repr

def oZero : Oct8 := { lo := qZero, hi := qZero }
def oNeg (u : Oct8) : Oct8 := { lo := qNeg u.lo, hi := qNeg u.hi }
def oConj (u : Oct8) : Oct8 := { lo := qConj u.lo, hi := qNeg u.hi }
def oAdd (u v : Oct8) : Oct8 := { lo := qAdd u.lo v.lo, hi := qAdd u.hi v.hi }
def oSub (u v : Oct8) : Oct8 := { lo := qSub u.lo v.lo, hi := qSub u.hi v.hi }
def oScale (s : Int) (u : Oct8) : Oct8 := { lo := qScale s u.lo, hi := qScale s u.hi }
def oDot (u v : Oct8) : Int := qDot u.lo v.lo + qDot u.hi v.hi
def oNormSq (u : Oct8) : Int := qNormSq u.lo + qNormSq u.hi

def oMul (u v : Oct8) : Oct8 :=
  { lo := qSub (qMul u.lo v.lo) (qMul (qConj v.hi) u.hi),
    hi := qAdd (qMul v.hi u.lo) (qMul u.hi (qConj v.lo)) }

private theorem oConj_oConj (u : Oct8) : oConj (oConj u) = u := by
  cases u
  simp only [oConj, qConj_qConj, qNeg_qNeg]

private theorem oConj_oScale (s : Int) (u : Oct8) : oConj (oScale s u) = oScale s (oConj u) := by
  cases u with
  | mk lo hi =>
    simp only [oConj, oScale, qConj_qScale, Oct8.mk.injEq, true_and]
    cases hi
    simp only [qNeg, qScale, Quat4.mk.injEq, Int.mul_neg, and_self]

private theorem oScale_oScale (s t : Int) (u : Oct8) :
    oScale s (oScale t u) = oScale (s * t) u := by
  cases u
  simp only [oScale, qScale_qScale]

private theorem oConj_oZero : oConj oZero = oZero := by
  decide

private theorem oAdd_zero_right (u : Oct8) : oAdd u oZero = u := by
  cases u
  simp only [oAdd, oZero, qAdd_zero_right]

private theorem oSub_self (u : Oct8) : oSub u u = oZero := by
  cases u
  simp only [oSub, oZero, qSub_self]

private theorem oAdd_sub_cancel_pair (a b : Oct8) :
    oAdd (oSub a b) (oAdd a b) = oScale 2 a := by
  cases a; cases b
  simp only [oAdd, oSub, oScale, Oct8.mk.injEq]
  constructor
  · rename_i al ah bl bh
    cases al; cases bl
    simp only [qAdd, qSub, qScale, Quat4.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rename_i al ah bl bh
    cases ah; cases bh
    simp only [qAdd, qSub, qScale, Quat4.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem oSub_add_cancel_pair (a b : Oct8) :
    oSub (oAdd a b) (oSub a b) = oScale 2 b := by
  cases a; cases b
  simp only [oAdd, oSub, oScale, Oct8.mk.injEq]
  constructor
  · rename_i al ah bl bh
    cases al; cases bl
    simp only [qAdd, qSub, qScale, Quat4.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rename_i al ah bl bh
    cases ah; cases bh
    simp only [qAdd, qSub, qScale, Quat4.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem oSub_neg_pair (a b : Oct8) :
    oSub (oSub a b) (oAdd a b) = oScale 2 (oNeg b) := by
  cases a; cases b
  simp only [oAdd, oSub, oScale, oNeg, Oct8.mk.injEq]
  constructor
  · rename_i al ah bl bh
    cases al; cases bl
    simp only [qAdd, qSub, qScale, qNeg, Quat4.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rename_i al ah bl bh
    cases ah; cases bh
    simp only [qAdd, qSub, qScale, qNeg, Quat4.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem oMul_scale_right (u : Oct8) (s : Int) (v : Oct8) :
    oMul u (oScale s v) = oScale s (oMul u v) := by
  cases u; cases v
  simp only [oMul, oScale, qConj_qScale, qMul_scale_left, qMul_scale_right, qScale_qSub, qScale_qAdd]

private theorem oMul_scale_left (s : Int) (u v : Oct8) :
    oMul (oScale s u) v = oScale s (oMul u v) := by
  cases u; cases v
  simp only [oMul, oScale, qConj_qScale, qMul_scale_left, qMul_scale_right, qScale_qSub, qScale_qAdd]

private theorem oMul_zero_right (u : Oct8) : oMul u oZero = oZero := by
  cases u
  simp only [oMul, oZero, qConj_qZero, qMul_zero_right, qSub_zero_right, qAdd_zero_right, Oct8.mk.injEq]
  constructor <;> (rename_i a b; cases a; cases b; simp [qMul, qZero, qSub])

private theorem oMul_neg_left (u v : Oct8) : oMul (oNeg u) v = oNeg (oMul u v) := by
  cases u with
  | mk ul uh =>
    cases v with
    | mk vl vh =>
      simp only [oMul, oNeg, qConj_qNeg, qMul_neg_left, qMul_neg_right, Oct8.mk.injEq]
      constructor
      · cases (qMul ul vl); cases (qMul (qConj vh) uh)
        simp only [qSub, qNeg, Quat4.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩
      · cases (qMul vh ul); cases (qMul uh (qConj vl))
        simp only [qAdd, qNeg, Quat4.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem oMul_neg_right (u v : Oct8) : oMul u (oNeg v) = oNeg (oMul u v) := by
  cases u with
  | mk ul uh =>
    cases v with
    | mk vl vh =>
      simp only [oMul, oNeg, qConj_qNeg, qMul_neg_left, qMul_neg_right, Oct8.mk.injEq]
      constructor
      · cases (qMul ul vl); cases (qMul (qConj vh) uh)
        simp only [qSub, qNeg, Quat4.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩
      · cases (qMul vh ul); cases (qMul uh (qConj vl))
        simp only [qAdd, qNeg, Quat4.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem oConj_mul_self (u : Oct8) :
    oMul (oConj u) u = { lo := { w := oNormSq u, x := 0, y := 0, z := 0 }, hi := qZero } := by
  cases u with
  | mk p q =>
    simp only [oMul, oConj, oNormSq, Oct8.mk.injEq]
    constructor
    · rw [qConj_mul_self, qMul_neg_right, qSub_neg_eq_add, qConj_mul_self]
      simp [qAdd, qNormSq]
    · have h : qMul (qNeg q) (qConj p) = qNeg (qMul q (qConj p)) := qMul_neg_left q (qConj p)
      rw [h, qAdd_neg_eq_sub, qSub_self]

private theorem oDot_self_eq_normSq (u : Oct8) : oDot u u = oNormSq u := by
  cases u with
  | mk lo hi =>
    cases lo; cases hi
    simp only [oDot, oNormSq, qDot, qNormSq]

private theorem oDot_neg_right (u v : Oct8) : oDot u (oNeg v) = -oDot u v := by
  cases u with
  | mk ul uh =>
    cases v with
    | mk vl vh =>
      cases ul; cases uh; cases vl; cases vh
      simp only [oDot, oNeg, qDot, qNeg, Int.mul_neg]
      omega

private theorem oNormSq_mul (u v : Oct8) : oNormSq (oMul u v) = oNormSq u * oNormSq v := by
  cases u with
  | mk p q =>
    cases v with
    | mk r s =>
      simp only [oNormSq, oMul]
      rw [qNormSq_sub, qNormSq_add, qNormSq_mul, qNormSq_mul, qNormSq_mul, qNormSq_mul]
      rw [qNormSq_conj, qNormSq_conj]
      rw [quat_cd_cross_dot p q r s]
      simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega

private theorem qCancelA (a b c : Quat4) :
    qSub (qSub a b) (qAdd (qNeg b) (qNeg c)) = qAdd a c := by
  cases a; cases b; cases c
  simp only [qAdd, qSub, qNeg, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qCancelB (a b c : Quat4) :
    qAdd (qAdd a b) (qNeg (qSub b c)) = qAdd a c := by
  cases a; cases b; cases c
  simp only [qAdd, qSub, qNeg, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qCancelC (a b c : Quat4) :
    qSub (qSub a b) (qNeg (qAdd c b)) = qAdd a c := by
  cases a; cases b; cases c
  simp only [qAdd, qSub, qNeg, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qCancelD (a b c : Quat4) :
    qAdd (qSub (qNeg b) (qNeg c)) (qAdd b a) = qAdd a c := by
  cases a; cases b; cases c
  simp only [qAdd, qSub, qNeg, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem oConj_mul_cancel (u v : Oct8) :
    oMul (oConj u) (oMul u v) = oScale (oNormSq u) v := by
  cases u with
  | mk p q =>
    cases v with
    | mk r s =>
      simp only [oMul, oConj, oScale, oNormSq, Oct8.mk.injEq]
      constructor
      · rw [qMul_sub_right, qConj_mul_cancel, qConj_qAdd, qConj_qMul, qConj_qMul, qConj_qConj]
        rw [qMul_add_left, qMul_neg_right, qMul_neg_right]
        rw [qMul_assoc (qConj p) (qConj s) q]
        rw [qMul_conj_mul_cancel q r]
        rw [qCancelA, qScale_add_scalar]
      · rw [qMul_add_left, qMul_conj_cancel, qMul_assoc q (qConj r) (qConj p)]
        rw [qConj_qSub, qConj_qMul, qConj_qMul, qConj_qConj]
        rw [qMul_neg_left, qMul_sub_right]
        rw [qMul_self_conj_cancel q s]
        rw [qCancelB, qScale_add_scalar]

private theorem oMul_oConj_cancel (u v : Oct8) :
    oMul (oMul v u) (oConj u) = oScale (oNormSq u) v := by
  cases u with
  | mk p q =>
    cases v with
    | mk r s =>
      simp only [oMul, oConj, oScale, oNormSq, Oct8.mk.injEq]
      constructor
      · rw [qMul_sub_left, qMul_conj_cancel, qConj_qNeg, qMul_neg_left, qMul_add_right]
        rw [qConj_mul_cancel q r]
        rw [qMul_assoc (qConj q) s (qConj p)]
        rw [qCancelC, qScale_add_scalar]
      · rw [qMul_sub_right, qMul_neg_left, qMul_neg_left]
        rw [qConj_qConj, qMul_add_left, qMul_assoc q r p, qMul_conj_mul_cancel p s]
        rw [qMul_self_conj_cancel q s]
        rw [qCancelD, qScale_add_scalar]

/-- Theorem 1 (Hurwitz 8D Single-Observer Zero Blindspot): up to 8D (octonions), a single
    observer reference satisfies exact norm multiplicativity and exact two-sided conjugate
    state recovery with zero zero-divisors. -/
theorem hurwitz_octonion_8d_single_observer_zero_blindspot (u v : Oct8) :
    oNormSq (oMul u v) = oNormSq u * oNormSq v ∧
    oMul (oConj u) (oMul u v) = oScale (oNormSq u) v ∧
    oMul (oMul v u) (oConj u) = oScale (oNormSq u) v :=
  ⟨oNormSq_mul u v, oConj_mul_cancel u v, oMul_oConj_cancel u v⟩

structure Bilat16 where
  left : Oct8
  right : Oct8
  deriving DecidableEq, Repr

def bZero : Bilat16 := { left := oZero, right := oZero }
def bAdd (a b : Bilat16) : Bilat16 := { left := oAdd a.left b.left, right := oAdd a.right b.right }
def bSub (a b : Bilat16) : Bilat16 := { left := oSub a.left b.left, right := oSub a.right b.right }
def bScale (s : Int) (a : Bilat16) : Bilat16 := { left := oScale s a.left, right := oScale s a.right }
def bPartner (a : Bilat16) : Bilat16 := { left := a.left, right := oNeg a.right }
def bDot (a b : Bilat16) : Int := oDot a.left b.left + oDot a.right b.right
def bNormSq (a : Bilat16) : Int := oNormSq a.left + oNormSq a.right

def bMul (a x : Bilat16) : Bilat16 :=
  { left := oSub (oMul a.left x.left) (oMul (oConj x.right) a.right),
    right := oAdd (oMul x.right a.left) (oMul a.right (oConj x.left)) }

def decodeLeftBlock (a yPos yNeg : Bilat16) : Bilat16 :=
  { left := oMul (oConj a.left) (oAdd yPos.left yNeg.left),
    right := oMul (oAdd yPos.right yNeg.right) (oConj a.left) }

def decodeRightBlock (a yPos yNeg : Bilat16) : Bilat16 :=
  { left := oConj (oMul (oConj a.right) (oSub yPos.right yNeg.right)),
    right := oConj (oMul (oSub yNeg.left yPos.left) (oConj a.right)) }

def bilatSyndrome (a yPos yNeg : Bilat16) : Bilat16 :=
  bSub (bScale (oNormSq a.right) (decodeLeftBlock a yPos yNeg))
       (bScale (oNormSq a.left) (decodeRightBlock a yPos yNeg))

def epistemicNeedsQuestion (syndromeNormSq synThreshSq : Int) : Bool :=
  synThreshSq < syndromeNormSq

def zdObs16 : Bilat16 :=
  { left := { lo := { w := 0, x := 1, y := 0, z := 0 }, hi := qZero },
    right := { lo := qZero, hi := { w := 0, x := 0, y := 1, z := 0 } } }

def zdState16 : Bilat16 :=
  { left := { lo := qZero, hi := { w := 0, x := 1, y := 0, z := 0 } },
    right := { lo := { w := 0, x := 0, y := -1, z := 0 }, hi := qZero } }

/-- Theorem 2 (16D Single-Observer Zero-Divisor Blindspot): combining two 8D octonion
    hemispheres yields a 16D sedenion space where a single nonzero observer sees zero
    on a nonzero state, while its orthogonal partner detects the full doubled energy. -/
theorem bilateral_16d_single_observer_zero_divisor_blindspot :
    bNormSq zdObs16 = 2 ∧
    bNormSq zdState16 = 2 ∧
    bMul zdObs16 zdState16 = bZero ∧
    bDot zdObs16 (bPartner zdObs16) = 0 ∧
    bNormSq (bMul (bPartner zdObs16) zdState16) = 8 := by
  decide

/-- Theorem 3 (16D Two-View Complementary Exact Fold Recovery): splitting a 16D observer
    into complementary balanced sign views (aL, +aR) and (aL, -aR) enables exact linear
    recovery of any 16D state through either 8D octonion block. -/
theorem bilateral_16d_two_view_exact_fold_recovery (a x : Bilat16) :
    let yPos := bMul a x
    let yNeg := bMul (bPartner a) x
    decodeLeftBlock a yPos yNeg = bScale (2 * oNormSq a.left) x ∧
    decodeRightBlock a yPos yNeg = bScale (2 * oNormSq a.right) x := by
  cases a with
  | mk aL aR =>
    cases x with
    | mk xL xR =>
      dsimp only [bMul, bPartner, decodeLeftBlock, decodeRightBlock, bScale]
      constructor
      · simp only [oMul_neg_right, Bilat16.mk.injEq]
        constructor
        · rw [show oAdd (oSub (oMul aL xL) (oMul (oConj xR) aR))
                (oSub (oMul aL xL) (oNeg (oMul (oConj xR) aR))) =
                oScale 2 (oMul aL xL) by
            cases (oMul aL xL) with
            | mk u1 u2 =>
              cases (oMul (oConj xR) aR) with
              | mk v1 v2 =>
                simp only [oAdd, oSub, oNeg, oScale, Oct8.mk.injEq]
                constructor
                · cases u1; cases v1; simp only [qAdd, qSub, qNeg, qScale, Quat4.mk.injEq]
                  exact ⟨by omega, by omega, by omega, by omega⟩
                · cases u2; cases v2; simp only [qAdd, qSub, qNeg, qScale, Quat4.mk.injEq]
                  exact ⟨by omega, by omega, by omega, by omega⟩]
          rw [oMul_scale_right, oConj_mul_cancel, oScale_oScale]
        · rw [oMul_neg_left]
          rw [show oAdd (oAdd (oMul xR aL) (oMul aR (oConj xL)))
                (oAdd (oMul xR aL) (oNeg (oMul aR (oConj xL)))) =
                oScale 2 (oMul xR aL) by
            cases (oMul xR aL) with
            | mk u1 u2 =>
              cases (oMul aR (oConj xL)) with
              | mk v1 v2 =>
                simp only [oAdd, oNeg, oScale, Oct8.mk.injEq]
                constructor
                · cases u1; cases v1; simp only [qAdd, qNeg, qScale, Quat4.mk.injEq]
                  exact ⟨by omega, by omega, by omega, by omega⟩
                · cases u2; cases v2; simp only [qAdd, qNeg, qScale, Quat4.mk.injEq]
                  exact ⟨by omega, by omega, by omega, by omega⟩]
          rw [oMul_scale_left, oMul_oConj_cancel, oScale_oScale]
      · simp only [oMul_neg_right, oMul_neg_left, Bilat16.mk.injEq]
        constructor
        · rw [show oSub (oAdd (oMul xR aL) (oMul aR (oConj xL)))
                (oAdd (oMul xR aL) (oNeg (oMul aR (oConj xL)))) =
                oScale 2 (oMul aR (oConj xL)) by
            cases (oMul xR aL) with
            | mk u1 u2 =>
              cases (oMul aR (oConj xL)) with
              | mk v1 v2 =>
                simp only [oAdd, oSub, oNeg, oScale, Oct8.mk.injEq]
                constructor
                · cases u1; cases v1; simp only [qAdd, qSub, qNeg, qScale, Quat4.mk.injEq]
                  exact ⟨by omega, by omega, by omega, by omega⟩
                · cases u2; cases v2; simp only [qAdd, qSub, qNeg, qScale, Quat4.mk.injEq]
                  exact ⟨by omega, by omega, by omega, by omega⟩]
          rw [oMul_scale_right, oConj_mul_cancel, oConj_oScale, oConj_oScale, oConj_oConj, oScale_oScale]
        · rw [show oSub (oSub (oMul aL xL) (oNeg (oMul (oConj xR) aR)))
                (oSub (oMul aL xL) (oMul (oConj xR) aR)) =
                oScale 2 (oMul (oConj xR) aR) by
            cases (oMul aL xL) with
            | mk u1 u2 =>
              cases (oMul (oConj xR) aR) with
              | mk v1 v2 =>
                simp only [oSub, oNeg, oScale, Oct8.mk.injEq]
                constructor
                · cases u1; cases v1; simp only [qSub, qNeg, qScale, Quat4.mk.injEq]
                  exact ⟨by omega, by omega, by omega, by omega⟩
                · cases u2; cases v2; simp only [qSub, qNeg, qScale, Quat4.mk.injEq]
                  exact ⟨by omega, by omega, by omega, by omega⟩]
          rw [oMul_scale_left, oMul_oConj_cancel, oConj_oScale, oConj_oScale, oConj_oConj, oScale_oScale]

/-- Theorem 4 (Cross-Hemisphere Syndrome, 1/2-Balance Orthogonality & Epistemic Question):
    the two bilateral views are orthogonal iff ||aL||^2 = ||aR||^2; the cross-block syndrome
    vanishes identically on all consistent 16D states (no false question) and fires strictly
    positive on unshared single-channel corruption. -/
theorem bilateral_cross_hemisphere_syndrome_and_balance_orthogonality
    (a x : Bilat16) (synThreshSq : Int)
    (hL : 0 < oNormSq a.left) (hR : 0 < oNormSq a.right) (hT : 0 ≤ synThreshSq) :
    (bDot a (bPartner a) = 0 ↔ oNormSq a.left = oNormSq a.right) ∧
    bilatSyndrome a (bMul a x) (bMul (bPartner a) x) = bZero ∧
    epistemicNeedsQuestion (bNormSq (bilatSyndrome a (bMul a x) (bMul (bPartner a) x))) synThreshSq = false ∧
    0 < (bilatSyndrome a { left := a.left, right := oZero } bZero).left.lo.w := by
  have hdec := bilateral_16d_two_view_exact_fold_recovery a x
  have hsyn0 : bilatSyndrome a (bMul a x) (bMul (bPartner a) x) = bZero := by
    dsimp only [bilatSyndrome]
    rw [hdec.1, hdec.2]
    cases x with
    | mk xl xr =>
      dsimp only [bSub, bScale, bZero]
      -- Direct explicit cancellation without division
      simp only [Bilat16.mk.injEq]
      constructor
      · cases xl; simp only [oSub, oScale, oZero, Oct8.mk.injEq]
        constructor
        · rename_i lo hi; cases lo; simp only [qSub, qScale, qZero, Quat4.mk.injEq, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; exact ⟨by omega, by omega, by omega, by omega⟩
        · rename_i lo hi; cases hi; simp only [qSub, qScale, qZero, Quat4.mk.injEq, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; exact ⟨by omega, by omega, by omega, by omega⟩
      · cases xr; simp only [oSub, oScale, oZero, Oct8.mk.injEq]
        constructor
        · rename_i lo hi; cases lo; simp only [qSub, qScale, qZero, Quat4.mk.injEq, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; exact ⟨by omega, by omega, by omega, by omega⟩
        · rename_i lo hi; cases hi; simp only [qSub, qScale, qZero, Quat4.mk.injEq, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨?_, hsyn0, ?_, ?_⟩
  · dsimp only [bDot, bPartner]
    rw [oDot_neg_right, oDot_self_eq_normSq, oDot_self_eq_normSq]
    omega
  · rw [hsyn0]
    dsimp only [epistemicNeedsQuestion, bNormSq, bZero, oNormSq, oZero, qNormSq, qZero]
    have hnot : ¬ (synThreshSq < 0) := by omega
    simp [hnot]
  · dsimp only [bilatSyndrome, decodeLeftBlock, decodeRightBlock, bSub, bScale, bZero]
    rw [oAdd_zero_right, oSub_self, oMul_zero_right, oConj_oZero, oConj_mul_self]
    simp only [oSub, oScale, oZero, qSub, qScale, qZero, Int.mul_zero, Int.sub_zero]
    exact Int.mul_pos hR hL

def obsRate (bDrift v gGrad : Int) : Int := bDrift + v * gGrad

/-- Theorem 5 (Active Motor Heading Reversal Unconfounds Drift vs. Gradient): passive
    single-heading observation confounds temporal drift with spatial slope identically,
    whereas pairing +v and -v separates both quantities without ambiguity. -/
theorem active_motor_heading_reversal_unconfounds_world_drift (bDrift v gGrad : Int) :
    obsRate (v * gGrad) v 0 = obsRate 0 v gGrad ∧
    obsRate bDrift v gGrad + obsRate bDrift (-v) gGrad = 2 * bDrift ∧
    obsRate bDrift v gGrad - obsRate bDrift (-v) gGrad = 2 * (v * gGrad) := by
  unfold obsRate
  simp only [Int.mul_zero, Int.neg_mul]
  exact ⟨by omega, by omega, by omega⟩

def torusCell16 (w1 w2 t : Nat) : Nat :=
  (((t * w1) % 16) / 4) * 4 + (((t * w2) % 16) / 4)

def addUniqueNat (acc : List Nat) (x : Nat) : List Nat :=
  if acc.contains x then acc else x :: acc

def distinctTorusCells (w1 w2 steps : Nat) : Nat :=
  ((List.range steps).foldl (fun acc t => addUniqueNat acc (torusCell16 w1 w2 t)) []).length

/-- Theorem 6 (Clifford-Torus Ergodic Coverage vs. Rational Chord Lock): coprime Vernier
    windings (1, 5) visit all 16/16 {+1,-1}^4 tesseract orthants in 16 ticks, whereas
    rational frequency locks collapse onto sparse 4/16 or 8/16 closed torus knots. -/
private def checkCellStep (w1 w2 : Nat) (acc : List Nat) (t : Nat) : List Nat :=
  addUniqueNat acc (torusCell16 w1 w2 t)

private theorem distinctTorusCells_eq_check (w1 w2 steps : Nat) :
    distinctTorusCells w1 w2 steps = ((List.range steps).foldl (checkCellStep w1 w2) []).length := rfl

theorem clifford_torus_coprime_ergodic_orthant_coverage_vs_rational_chord_lock :
    distinctTorusCells 1 5 16 = 16 ∧
    distinctTorusCells 1 1 64 = 4 ∧
    distinctTorusCells 2 4 64 = 8 ∧
    distinctTorusCells 4 8 64 = 4 := by
  have h15 : distinctTorusCells 1 5 16 = 16 := by decide
  have hper16 : ∀ w1 w2 t : Nat, torusCell16 w1 w2 (t + 16) = torusCell16 w1 w2 t := by
    intro w1 w2 t
    unfold torusCell16
    have h1 : (t + 16) * w1 % 16 = t * w1 % 16 := by
      rw [Nat.add_mul, Nat.add_mod, show 16 * w1 % 16 = 0 by simp, Nat.add_zero, Nat.mod_mod]
    have h2 : (t + 16) * w2 % 16 = t * w2 % 16 := by
      rw [Nat.add_mul, Nat.add_mod, show 16 * w2 % 16 = 0 by simp, Nat.add_zero, Nat.mod_mod]
    rw [h1, h2]
  have hadd_id : ∀ (acc : List Nat) (x : Nat), acc.contains x = true → addUniqueNat acc x = acc := by
    intro acc x hx; unfold addUniqueNat; rw [if_pos hx]
  have hsame16 : ∀ w1 w2 : Nat,
      (∀ t : Nat, t < 16 → ((List.range 16).foldl (checkCellStep w1 w2) []).contains (torusCell16 w1 w2 t) = true) →
      ∀ k : Nat, (List.range (16 + k)).foldl (checkCellStep w1 w2) [] =
                 (List.range 16).foldl (checkCellStep w1 w2) [] := by
    intro w1 w2 hcov k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 16 + (k + 1) = (16 + k) + 1 by omega, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      unfold checkCellStep
      have hmod : torusCell16 w1 w2 (16 + k) = torusCell16 w1 w2 (k % 16) := by
        have hstep : ∀ q r : Nat, torusCell16 w1 w2 (r + 16 * q) = torusCell16 w1 w2 r := by
          intro q r
          induction q with
          | zero => simp
          | succ q ihq =>
            rw [show r + 16 * (q + 1) = (r + 16 * q) + 16 by omega, hper16, ihq]
        have hdiv := Nat.div_add_mod k 16
        rw [show 16 + k = k % 16 + 16 * (k / 16 + 1) by omega, hstep]
      rw [hmod]
      exact hadd_id _ _ (hcov (k % 16) (Nat.mod_lt k (by omega)))
  have hc11 : distinctTorusCells 1 1 64 = 4 := by
    rw [distinctTorusCells_eq_check, show (64 : Nat) = 16 + 48 by decide, hsame16 1 1 (by decide) 48]
    decide
  have hc24 : distinctTorusCells 2 4 64 = 8 := by
    rw [distinctTorusCells_eq_check, show (64 : Nat) = 16 + 48 by decide, hsame16 2 4 (by decide) 48]
    decide
  have hc48 : distinctTorusCells 4 8 64 = 4 := by
    rw [distinctTorusCells_eq_check, show (64 : Nat) = 16 + 48 by decide, hsame16 4 8 (by decide) 48]
    decide
  exact ⟨h15, hc11, hc24, hc48⟩

def seqLockAccept (seqBegin seqEnd : Nat) : Bool :=
  (seqBegin % 2 == 0) && (seqBegin == seqEnd)

/-- Theorem 7 (Asynchronous Callosum SeqLock Torn-Read Rejection): a lock-free reader
    accepts an even, matching generation snapshot and rejects odd writer-active states,
    straddling odd transitions, and multi-generation overwrites identically. -/
theorem async_callosum_seqlock_torn_read_rejection_and_atomic_snapshot
    (gen stepDelta : Nat) (hd : 1 ≤ stepDelta) :
    seqLockAccept (2 * gen) (2 * gen) = true ∧
    seqLockAccept (2 * gen + 1) (2 * gen + 1) = false ∧
    seqLockAccept (2 * gen) (2 * gen + 1) = false ∧
    seqLockAccept (2 * gen) (2 * (gen + stepDelta)) = false := by
  unfold seqLockAccept
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmod : (2 * gen) % 2 = 0 := by omega
    simp [hmod]
  · have hmod : (2 * gen + 1) % 2 = 1 := by omega
    simp [hmod]
  · have hne : ¬ (2 * gen = 2 * gen + 1) := by omega
    simp [hne]
  · have hne : ¬ (2 * gen = 2 * (gen + stepDelta)) := by omega
    simp [hne]

private theorem sq_nonneg_int (d : Int) : 0 ≤ d * d := by
  if h : 0 ≤ d then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -d := by omega
    have heq : d * d = (-d) * (-d) := by
      simp [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg hn hn

private theorem qNormSq_scale (s : Int) (q : Quat4) :
    qNormSq (qScale s q) = s * s * qNormSq q := by
  cases q
  simp only [qNormSq, qScale, Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

/-- Theorem 8 (Zero-SFU FMA Unit-Sphere Newton Polisher Quadratic Contraction):
    clearing denominators for q' = q * (1.5 - 0.5 * ||q||^2) at scale m gives
    4*m^3 - ||qPol||^2 = (m - ||q||^2)^2 * (4*m - ||q||^2) >= 0 for ||q||^2 <= 4*m,
    crushing float32 ULP drift quadratically without divisions, SFUs, or unit overshoot. -/
theorem zero_sfu_fma_unit_polisher_quadratic_contraction
    (m : Int) (q : Quat4)
    (h4 : qNormSq q ≤ 4 * m) :
    let n := qNormSq q
    let qPol := qScale (3 * m - n) q
    4 * m * m * m - qNormSq qPol = (m - n) * (m - n) * (4 * m - n) ∧
    qNormSq qPol ≤ 4 * m * m * m := by
  dsimp only
  have h3 : ∀ x : Int, 3 * x = x + x + x := by intro x; omega
  have h4eq : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
  have hid : 4 * m * m * m - qNormSq (qScale (3 * m - qNormSq q) q) =
      (m - qNormSq q) * (m - qNormSq q) * (4 * m - qNormSq q) := by
    rw [qNormSq_scale]
    simp only [h3, h4eq, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ (m - qNormSq q) * (m - qNormSq q) * (4 * m - qNormSq q) :=
    Int.mul_nonneg (sq_nonneg_int (m - qNormSq q)) (by omega)
  omega

structure Dir4 where
  e : Int
  n : Int
  w : Int
  s : Int
  deriving DecidableEq, Repr

def hppScatter2 (d : Dir4) : Dir4 :=
  { e := d.e + d.n - d.w + d.s,
    n := d.e + d.n + d.w - d.s,
    w := -d.e + d.n + d.w + d.s,
    s := d.e - d.n + d.w + d.s }

def dirMass (d : Dir4) : Int := d.e + d.n + d.w + d.s
def dirFluxX (d : Dir4) : Int := d.e - d.w
def dirFluxY (d : Dir4) : Int := d.n - d.s
def dirEnergySq (d : Dir4) : Int := d.e * d.e + d.n * d.n + d.w * d.w + d.s * d.s
def dirScale (c : Int) (d : Dir4) : Dir4 :=
  { e := c * d.e, n := c * d.n, w := c * d.w, s := c * d.s }

/-- Theorem 9 (HPP / TLM 90-Degree Head-On Unitary Wave Scattering):
    the 2x-scaled 4-port cardinal scattering matrix maps head-on (a, 0, a, 0) to
    orthogonal (0, 2a, 0, 2a), preserves mass and net vector flux up to scale 2,
    conserves exact L2 wave energy (scale 4 = 2^2), and is strictly involutive (U^2 = I). -/
theorem hpp_tlm_90deg_headon_unitary_wave_scattering (d : Dir4) (a : Int) :
    let d' := hppScatter2 d
    hppScatter2 { e := a, n := 0, w := a, s := 0 } = { e := 0, n := 2 * a, w := 0, s := 2 * a } ∧
    dirMass d' = 2 * dirMass d ∧
    dirFluxX d' = 2 * dirFluxX d ∧
    dirFluxY d' = 2 * dirFluxY d ∧
    dirEnergySq d' = 4 * dirEnergySq d ∧
    hppScatter2 d' = dirScale 4 d := by
  dsimp only
  cases d with
  | mk e n w s =>
    have h2 : ∀ x : Int, 2 * x = x + x := by intro x; omega
    have h4eq : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hppScatter2, Dir4.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp only [hppScatter2, dirMass]
      omega
    · simp only [hppScatter2, dirFluxX]
      omega
    · simp only [hppScatter2, dirFluxY]
      omega
    · simp only [hppScatter2, dirEnergySq, h4eq, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
        Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    · simp only [hppScatter2, dirScale, Dir4.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩

end QCPF.BilateralZeroDivisorAndCliffordErgodicity
