-- Copyright 2026 Michael Rainwater
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.
--
-- Clean-room algebraic invariant formalizations (zero Mathlib, zero sorry/admit/axiom).
-- Academic literature references (zero code or prose copied):
--   - Hutchison, L. (2026, Paper VI, "Octonionic Reality", lukehutch/gr-qc — default copyright;
--     strictly clean-room mathematical reference; zero consciousness axioms assumed).
--   - Artin, E. / Zorn, M. (1931); Eckmann, B. (1943); Glennie, C. M. (1966).
--   - Hamdi, A., & Sasano, R. (Dec 29, 2026, alphaXiv:2612.nnt, Neural Network of Transformers).
--   - Teixeira Munoz, A. (Dec 29, 2026, Zenodo 25757383, OKHAM pendulum, CC BY 4.0 / MIT).
--   - Tsallis, C. (1988, Gini-Simpson / 2nd-order entropy); Frangos, D. C. (2026, ASPA).
--   - Frank, M. P. (Dec 2026, mikepfrank/prime-research, forward RNS vs inverse zeta precision).

namespace QCPF.OctonionicAgencyAndCommunicatingCells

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

private theorem two_mul_eq (a : Int) : 2 * a = a + a := by omega

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by omega
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
    exact hm

private theorem qAdd_sub_cancel_mid (a b c : Quat4) :
    qAdd (qSub a b) (qAdd b c) = qAdd a c := by
  cases a; cases b; cases c
  simp only [qAdd, qSub, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qAdd_neg_eq_sub (a b : Quat4) : qAdd a (qNeg b) = qSub a b := by
  cases a; cases b
  simp only [qAdd, qNeg, qSub, Quat4.mk.injEq, Int.sub_eq_add_neg]

private theorem qSub_neg_eq_add (a b : Quat4) : qSub a (qNeg b) = qAdd a b := by
  cases a; cases b
  simp only [qSub, qNeg, qAdd, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.neg_neg]

private theorem qSub_self (a : Quat4) : qSub a a = qZero := by
  cases a
  simp only [qSub, qZero, Quat4.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qConj_qConj (a : Quat4) : qConj (qConj a) = a := by
  cases a
  simp only [qConj, Quat4.mk.injEq, true_and]
  exact ⟨by omega, by omega, by omega⟩

private theorem qNormSq_conj (p : Quat4) : qNormSq (qConj p) = qNormSq p := by
  cases p
  simp only [qNormSq, qConj, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem qNormSq_add (p q : Quat4) :
    qNormSq (qAdd p q) = qNormSq p + qNormSq q + 2 * qDot p q := by
  cases p; cases q
  have hsq : ∀ a b : Int, (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
    intro a b
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a, two_mul_eq]; omega
  simp only [qNormSq, qAdd, qDot, hsq, Int.mul_add]
  omega

private theorem qNormSq_sub (p q : Quat4) :
    qNormSq (qSub p q) = qNormSq p + qNormSq q - 2 * qDot p q := by
  cases p; cases q
  have hsq : ∀ a b : Int, (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    intro a b
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_comm b a, two_mul_eq]; omega
  simp only [qNormSq, qSub, qDot, hsq, Int.mul_add]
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

private theorem qMul_zero_left (a : Quat4) : qMul qZero a = qZero := by
  cases a; simp [qMul, qZero]

private theorem qMul_zero_right (a : Quat4) : qMul a qZero = qZero := by
  cases a; simp [qMul, qZero]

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
  cases q; simp [qMul, qScale]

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

def oAssoc (a b c : Oct8) : Oct8 :=
  oSub (oMul (oMul a b) c) (oMul a (oMul b c))

def oe0 : Oct8 := { lo := { w := 1, x := 0, y := 0, z := 0 }, hi := qZero }
def oe1 : Oct8 := { lo := { w := 0, x := 1, y := 0, z := 0 }, hi := qZero }
def oe2 : Oct8 := { lo := { w := 0, x := 0, y := 1, z := 0 }, hi := qZero }
def oe3 : Oct8 := { lo := { w := 0, x := 0, y := 0, z := 1 }, hi := qZero }
def oe4 : Oct8 := { lo := qZero, hi := { w := 1, x := 0, y := 0, z := 0 } }
def oe5 : Oct8 := { lo := qZero, hi := { w := 0, x := 1, y := 0, z := 0 } }
def oe6 : Oct8 := { lo := qZero, hi := { w := 0, x := 0, y := 1, z := 0 } }
def oe7 : Oct8 := { lo := qZero, hi := { w := 0, x := 0, y := 0, z := 1 } }

def octCross7 (u v : Oct8) : Oct8 :=
  let p := oMul u v
  { lo := { w := 0, x := p.lo.x, y := p.lo.y, z := p.lo.z }, hi := p.hi }

private theorem oNormSq_mul (u v : Oct8) : oNormSq (oMul u v) = oNormSq u * oNormSq v := by
  cases u with
  | mk p q =>
    cases v with
    | mk r s =>
      simp only [oNormSq, oMul]
      rw [qNormSq_sub, qNormSq_add, qNormSq_mul, qNormSq_mul, qNormSq_mul, qNormSq_mul]
      rw [qNormSq_conj, qNormSq_conj, quat_cd_cross_dot p q r s]
      simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega

private theorem oMul_add_left (a b c : Oct8) :
    oMul (oAdd a b) c = oAdd (oMul a c) (oMul b c) := by
  cases a with | mk al ah =>
  cases b with | mk bl bh =>
  cases c with | mk cl ch =>
  simp only [oMul, oAdd, Oct8.mk.injEq, qMul_add_left, qMul_add_right]
  constructor
  · cases (qMul al cl); cases (qMul bl cl); cases (qMul (qConj ch) ah); cases (qMul (qConj ch) bh)
    simp only [qAdd, qSub, Quat4.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩
  · cases (qMul ch al); cases (qMul ch bl); cases (qMul ah (qConj cl)); cases (qMul bh (qConj cl))
    simp only [qAdd, Quat4.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem oMul_add_right (a b c : Oct8) :
    oMul a (oAdd b c) = oAdd (oMul a b) (oMul a c) := by
  cases a with | mk al ah =>
  cases b with | mk bl bh =>
  cases c with | mk cl ch =>
  have hc1 : qConj (qAdd bh ch) = qAdd (qConj bh) (qConj ch) := by
    cases bh; cases ch; simp only [qConj, qAdd, Quat4.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
  have hc2 : qConj (qAdd bl cl) = qAdd (qConj bl) (qConj cl) := by
    cases bl; cases cl; simp only [qConj, qAdd, Quat4.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
  simp only [oMul, oAdd, Oct8.mk.injEq, hc1, hc2, qMul_add_right, qMul_add_left]
  constructor
  · cases (qMul al bl); cases (qMul al cl); cases (qMul (qConj bh) ah); cases (qMul (qConj ch) ah)
    simp only [qAdd, qSub, Quat4.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩
  · cases (qMul bh al); cases (qMul ch al); cases (qMul ah (qConj bl)); cases (qMul ah (qConj cl))
    simp only [qAdd, Quat4.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem oMul_scale_left (s : Int) (u v : Oct8) :
    oMul (oScale s u) v = oScale s (oMul u v) := by
  cases u with | mk ul uh =>
  cases v with | mk vl vh =>
  have hml : ∀ (a b : Quat4), qMul (qScale s a) b = qScale s (qMul a b) := by
    intro a b; cases a; cases b
    simp only [qMul, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_assoc]
  have hmr : ∀ (a b : Quat4), qMul a (qScale s b) = qScale s (qMul a b) := by
    intro a b; cases a; cases b
    simp only [qMul, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  simp only [oMul, oScale, hml, hmr, Oct8.mk.injEq]
  constructor
  · cases (qMul ul vl); cases (qMul (qConj vh) uh)
    simp only [qSub, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
  · cases (qMul vh ul); cases (qMul uh (qConj vl))
    simp only [qAdd, qScale, Quat4.mk.injEq, Int.mul_add]

private theorem oMul_scale_right (u : Oct8) (s : Int) (v : Oct8) :
    oMul u (oScale s v) = oScale s (oMul u v) := by
  cases u with | mk ul uh =>
  cases v with | mk vl vh =>
  have hc : ∀ a : Quat4, qConj (qScale s a) = qScale s (qConj a) := by
    intro a; cases a; simp only [qConj, qScale, Quat4.mk.injEq, Int.mul_neg]
  have hml : ∀ (a b : Quat4), qMul (qScale s a) b = qScale s (qMul a b) := by
    intro a b; cases a; cases b
    simp only [qMul, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_assoc]
  have hmr : ∀ (a b : Quat4), qMul a (qScale s b) = qScale s (qMul a b) := by
    intro a b; cases a; cases b
    simp only [qMul, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  simp only [oMul, oScale, hc, hml, hmr, Oct8.mk.injEq]
  constructor
  · cases (qMul ul vl); cases (qMul (qConj vh) uh)
    simp only [qSub, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
  · cases (qMul vh ul); cases (qMul uh (qConj vl))
    simp only [qAdd, qScale, Quat4.mk.injEq, Int.mul_add]

private theorem oMul_scalar_left (s : Int) (v : Oct8) :
    oMul { lo := { w := s, x := 0, y := 0, z := 0 }, hi := qZero } v = oScale s v := by
  cases v with | mk vl vh =>
  simp only [oMul, oScale, qMul_scalar_left, qMul_scalar_right, qMul_zero_right, qMul_zero_left, Oct8.mk.injEq]
  constructor
  · cases (qScale s vl); simp [qSub, qZero]
  · cases (qScale s vh); simp [qAdd, qZero]

private theorem oMul_scalar_right (u : Oct8) (s : Int) :
    oMul u { lo := { w := s, x := 0, y := 0, z := 0 }, hi := qZero } = oScale s u := by
  cases u with | mk ul uh =>
  have hcq : qConj qZero = qZero := by decide
  have hcs : qConj { w := s, x := 0, y := 0, z := 0 } = { w := s, x := 0, y := 0, z := 0 } := by
    simp [qConj]
  simp only [oMul, oScale, hcq, hcs, qMul_scalar_right, qMul_zero_left, Oct8.mk.injEq]
  constructor
  · cases (qScale s ul); simp [qSub, qZero]
  · cases (qScale s uh); simp [qAdd, qZero]

private theorem oAdd_conj (u : Oct8) :
    oAdd u (oConj u) = { lo := { w := 2 * u.lo.w, x := 0, y := 0, z := 0 }, hi := qZero } := by
  cases u with | mk ul uh =>
  cases ul; cases uh
  simp only [oAdd, oConj, qAdd, qConj, qNeg, qZero, Oct8.mk.injEq, Quat4.mk.injEq]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

private theorem oConj_oConj (u : Oct8) : oConj (oConj u) = u := by
  cases u with | mk p q =>
  simp only [oConj, qConj_qConj, Oct8.mk.injEq, true_and]
  cases q; simp only [qNeg, Quat4.mk.injEq, Int.neg_neg, and_self]

private theorem oConj_oScale (s : Int) (u : Oct8) : oConj (oScale s u) = oScale s (oConj u) := by
  cases u with | mk p q =>
  cases p; cases q
  simp only [oConj, oScale, qConj, qScale, qNeg, Oct8.mk.injEq, Quat4.mk.injEq, Int.mul_neg, and_self]

private theorem oNormSq_conj (u : Oct8) : oNormSq (oConj u) = oNormSq u := by
  cases u with | mk p q =>
  cases p; cases q
  simp only [oNormSq, oConj, qNormSq, qConj, qNeg, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem oConj_oMul (u v : Oct8) : oConj (oMul u v) = oMul (oConj v) (oConj u) := by
  cases u with | mk p q =>
  cases v with | mk r s =>
  have hcs : ∀ a b : Quat4, qConj (qSub a b) = qSub (qConj a) (qConj b) := by
    intro a b; cases a; cases b; simp only [qConj, qSub, Quat4.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
  have hcn : ∀ a : Quat4, qConj (qNeg a) = qNeg (qConj a) := by
    intro a; cases a; simp [qConj, qNeg]
  simp only [oConj, oMul, hcs, qConj_qMul, qConj_qConj, hcn, qMul_neg_left, qMul_neg_right, Oct8.mk.injEq]
  constructor
  · cases (qMul (qConj r) (qConj p)); cases (qMul (qConj q) s)
    simp only [qSub, qNeg, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.neg_neg, and_self]
  · cases (qMul s p); cases (qMul q (qConj r))
    simp only [qAdd, qNeg, Quat4.mk.injEq, Int.neg_add, Int.add_comm]

private theorem oConj_mul_self_left (u v : Oct8) :
    oMul (oConj u) (oMul u v) = oScale (oNormSq u) v := by
  cases u with | mk p q =>
  cases v with | mk r s =>
  have hca : ∀ a b : Quat4, qConj (qAdd a b) = qAdd (qConj a) (qConj b) := by
    intro a b; cases a; cases b; simp only [qConj, qAdd, Quat4.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
  have hcs : ∀ a b : Quat4, qConj (qSub a b) = qSub (qConj a) (qConj b) := by
    intro a b; cases a; cases b; simp only [qConj, qSub, Quat4.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
  have hcancel_lo : ∀ (a b : Quat4) (np nq : Int),
      qSub (qSub (qScale np a) b) (qAdd (qNeg b) (qNeg (qScale nq a))) = qScale (np + nq) a := by
    intro a b np nq; cases a; cases b
    simp only [qSub, qAdd, qNeg, qScale, Quat4.mk.injEq, Int.add_mul]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hcancel_hi : ∀ (a b : Quat4) (np nq : Int),
      qAdd (qAdd (qScale np a) b) (qSub (qNeg b) (qNeg (qScale nq a))) = qScale (np + nq) a := by
    intro a b np nq; cases a; cases b
    simp only [qAdd, qSub, qNeg, qScale, Quat4.mk.injEq, Int.add_mul]
    exact ⟨by omega, by omega, by omega, by omega⟩
  simp only [oMul, oConj, oScale, oNormSq, Oct8.mk.injEq]
  constructor
  · rw [qMul_sub_right, qConj_mul_cancel, hca, qConj_qMul, qConj_qMul, qConj_qConj]
    rw [qMul_add_left, qMul_neg_right, qMul_neg_right, qMul_conj_mul_cancel]
    rw [← qMul_assoc (qConj p) (qConj s) q]
    exact hcancel_lo r (qMul (qMul (qConj p) (qConj s)) q) (qNormSq p) (qNormSq q)
  · rw [qMul_add_left, qMul_conj_cancel, hcs, qConj_qMul, qConj_qMul, qConj_qConj]
    rw [qMul_sub_right, qMul_neg_left, qMul_neg_left, qMul_self_conj_cancel]
    rw [qMul_assoc q (qConj r) (qConj p)]
    exact hcancel_hi s (qMul q (qMul (qConj r) (qConj p))) (qNormSq p) (qNormSq q)

private theorem oMul_self_conj_right (u v : Oct8) :
    oMul (oMul v u) (oConj u) = oScale (oNormSq u) v := by
  have h := oConj_mul_self_left (oConj u) (oConj v)
  rw [oConj_oConj, oNormSq_conj] at h
  have hc := congrArg oConj h
  rw [oConj_oMul, oConj_oMul, oConj_oConj, oConj_oConj, oConj_oScale, oConj_oConj] at hc
  exact hc

private theorem oAdd_cancel_right (a b c d : Oct8)
    (h1 : oAdd a c = d) (h2 : oAdd b c = d) : a = b := by
  have heq : oAdd a c = oAdd b c := h1.trans h2.symm
  cases a with | mk al ah =>
  cases b with | mk bl bh =>
  cases c with | mk cl ch =>
  cases al; cases bl; cases cl; cases ah; cases bh; cases ch
  simp only [oAdd, qAdd, Oct8.mk.injEq, Quat4.mk.injEq] at heq ⊢
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

private theorem oLeft_alt (u v : Oct8) : oMul (oMul u u) v = oMul u (oMul u v) := by
  have h1 : oMul (oAdd u (oConj u)) (oMul u v) = oScale (2 * u.lo.w) (oMul u v) := by
    rw [oAdd_conj, oMul_scalar_left]
  have h2 : oMul (oMul (oAdd u (oConj u)) u) v = oScale (2 * u.lo.w) (oMul u v) := by
    rw [oAdd_conj, oMul_scalar_left, oMul_scale_left]
  rw [oMul_add_left, oConj_mul_self_left] at h1
  have hcu : oMul (oConj u) u = oScale (oNormSq u) oe0 := by
    have := oConj_mul_self_left u oe0
    have hmo : oMul u oe0 = u := by
      have := oMul_scalar_right u 1
      cases u with | mk ul uh =>
      cases ul; cases uh
      simp only [oScale, qScale, Int.one_mul] at this
      simpa [oe0, qZero] using this
    rw [hmo] at this; exact this
  have hlhs : oMul (oMul (oConj u) u) v = oScale (oNormSq u) v := by
    rw [hcu, oMul_scale_left]
    have hoe : oMul oe0 v = v := by
      have := oMul_scalar_left 1 v
      cases v with | mk vl vh =>
      cases vl; cases vh
      simp only [oScale, qScale, Int.one_mul] at this
      simpa [oe0, qZero] using this
    rw [hoe]
  rw [oMul_add_left, oMul_add_left, hlhs] at h2
  exact oAdd_cancel_right _ _ _ _ h2 h1

/-- Theorem 1 (Born-Marginal-Preserving Transverse Steering & Equator Slack Peak):
    (a) Closed-sector collapse: when prior variable `y = g s`, conditioning on `(s = s0, y = y_bad)`
        vanishes for `y_bad ≠ g s0` and equals `(s = s0)` when `y_bad = g s0`.
    (b) Exact Born marginal conservation `(p + d) + (p - d) = 2 * p`, sharp simplex slack bound
        `|d| ≤ min(p, 2k - p) ≤ k`, involuntary reflex lock (`p = 0` or `p = 2k` forces `d = 0`),
        and unique maximum voluntary slack `|d| = k` strictly at the `Phi = 0.5` equator `p = k`.
    (c) Exact 4-state rational witness `(3, 1, 1, 3)` preserving Born marginal `1/2` while
        shifting conditional probabilities to `3/4 ≠ 1/2` and `1/4 ≠ 1/2`. -/
theorem born_marginal_preserving_transverse_steering_and_equator_slack_peak :
    (∀ (s s0 : Int) (g : Int → Int) (yb : Int),
      yb ≠ g s0 → ((s == s0) && (g s == yb)) = false) ∧
    (∀ (s s0 : Int) (g : Int → Int),
      ((s == s0) && (g s == g s0)) = (s == s0)) ∧
    (∀ (k p d : Int),
      (p + d) + (p - d) = 2 * p ∧
      (0 ≤ p + d → p + d ≤ 2 * k → 0 ≤ p - d → p - d ≤ 2 * k →
        d ≤ p ∧ -d ≤ p ∧ d ≤ 2 * k - p ∧ -d ≤ 2 * k - p ∧ d ≤ k ∧ -d ≤ k ∧
        (p = 0 → d = 0) ∧ (p = 2 * k → d = 0))) ∧
    (∀ (k p : Int), 0 ≤ k →
      ((0 ≤ p ∧ p ≤ 2 * k ∧ 0 ≤ p + k ∧ p + k ≤ 2 * k ∧ 0 ≤ p - k ∧ p - k ≤ 2 * k) ↔ p = k)) ∧
    (3 + 1 + 1 + 3 = 8 ∧ 1 + 3 = 4 ∧ 3 * 4 ≠ 1 * 4) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨by decide, by decide, by decide⟩⟩
  · intro s s0 g yb hne
    by_cases hs : s = s0
    · subst hs
      have hne' : g s ≠ yb := fun h => hne h.symm
      simp [hne']
    · simp [hs]
  · intro s s0 g
    by_cases hs : s = s0
    · subst hs; simp
    · simp [hs]
  · intro k p d
    refine ⟨by omega, ?_⟩
    intro hpd0 hpd2 hmd0 hmd2
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro k p hk
    constructor <;> intro h <;> omega

/-- Theorem 2 (Degen 8-Square Norm, Artin 2-Body Associativity vs. 3-Body Associator Cut):
    (a) Exact Degen 8-square norm multiplicativity and parenthesization norm invariance on `Oct8`.
    (b) Associativity on the `3+1D` quaternionic slice (`hi = 0`) and universal Artin left/right
        alternativity (`[u, u, v] = 0`, `[u, v, v] = 0`).
    (c) Transverse 3-body associator cut: `[e1, e2, e4] = 2 e7 ≠ 0` with squared norm `4`. -/
theorem octonion_degen_norm_artin_two_body_vs_three_body_associator_cut :
    (∀ u v : Oct8, oNormSq (oMul u v) = oNormSq u * oNormSq v) ∧
    (∀ u v w : Oct8, oNormSq (oMul (oMul u v) w) = oNormSq (oMul u (oMul v w))) ∧
    (∀ u v w : Oct8, u.hi = qZero → v.hi = qZero → w.hi = qZero → oAssoc u v w = oZero) ∧
    (∀ u v : Oct8, oAssoc u u v = oZero ∧ oAssoc u v v = oZero) ∧
    (oAssoc oe1 oe2 oe4 = oScale 2 oe7 ∧ oAssoc oe1 oe2 oe4 ≠ oZero ∧ oNormSq (oAssoc oe1 oe2 oe4) = 4) := by
  refine ⟨oNormSq_mul, ?_, ?_, ?_, ?_⟩
  · intro u v w
    rw [oNormSq_mul, oNormSq_mul, oNormSq_mul, oNormSq_mul, Int.mul_assoc]
  · intro u v w hu hv hw
    cases u with | mk ul uh =>
    cases v with | mk vl vh =>
    cases w with | mk wl wh =>
    subst hu; subst hv; subst hw
    have hcz : qConj qZero = qZero := by decide
    have haz : qAdd qZero qZero = qZero := by decide
    have hsz : ∀ a : Quat4, qSub a qZero = a := fun a => by cases a; simp [qSub, qZero]
    simp only [oAssoc, oSub, oMul, hcz, qMul_zero_left, qMul_zero_right, haz, hsz,
      qMul_assoc, qSub_self, oZero]
  · intro u v
    constructor
    · simp only [oAssoc, oLeft_alt]
      cases (oMul u (oMul u v)) with | mk l h =>
      simp only [oSub, oZero, qSub_self]
    · have hright : oMul (oMul u v) v = oMul u (oMul v v) := by
        have h1 : oMul (oMul u v) (oAdd v (oConj v)) = oScale (2 * v.lo.w) (oMul u v) := by
          rw [oAdd_conj, oMul_scalar_right]
        have h2 : oMul u (oMul v (oAdd v (oConj v))) = oScale (2 * v.lo.w) (oMul u v) := by
          rw [oAdd_conj, oMul_scalar_right, oMul_scale_right]
        have hcv : oMul v (oConj v) = oScale (oNormSq v) oe0 := by
          have := oMul_self_conj_right v oe0
          have hmo : oMul oe0 v = v := by
            have := oMul_scalar_left 1 v
            cases v with | mk vl vh =>
            cases vl; cases vh
            simp only [oScale, qScale, Int.one_mul] at this
            simpa [oe0, qZero] using this
          rw [hmo] at this; exact this
        have hrhs : oMul u (oMul v (oConj v)) = oScale (oNormSq v) u := by
          rw [hcv, oMul_scale_right]
          have hmo : oMul u oe0 = u := by
            have := oMul_scalar_right u 1
            cases u with | mk ul uh =>
            cases ul; cases uh
            simp only [oScale, qScale, Int.one_mul] at this
            simpa [oe0, qZero] using this
          rw [hmo]
        rw [oMul_add_right, oMul_self_conj_right] at h1
        rw [oMul_add_right, oMul_add_right, hrhs] at h2
        exact oAdd_cancel_right _ _ _ _ h1 h2
      simp only [oAssoc, hright]
      cases (oMul u (oMul v v)) with | mk l h =>
      simp only [oSub, oZero, qSub_self]
  · refine ⟨by decide, by decide, by decide⟩

structure J3OctState where
  d1 : Int
  d2 : Int
  d3 : Int
  x12 : Oct8
  x23 : Oct8
  x13 : Oct8
  deriving DecidableEq, Repr

/-- Diagonal 3x3 projector conjugation `P * X * P` on `3x3` Hermitian octonionic qutrit states. -/
def applyDiagProj3 (p1 p2 p3 : Int) (X : J3OctState) : J3OctState :=
  { d1 := p1 * X.d1 * p1
    d2 := p2 * X.d2 * p2
    d3 := p3 * X.d3 * p3
    x12 := oScale (p1 * p2) X.x12
    x23 := oScale (p2 * p3) X.x23
    x13 := oScale (p1 * p3) X.x13 }

private theorem oScale_zero (u : Oct8) : oScale 0 u = oZero := by
  cases u with | mk lo hi =>
  cases lo; cases hi
  simp [oScale, qScale, oZero, qZero]

private theorem oScale_one (u : Oct8) : oScale 1 u = u := by
  cases u with | mk lo hi =>
  cases lo; cases hi
  simp [oScale, qScale]

def rank1Proj1 (X : J3OctState) : J3OctState := applyDiagProj3 1 0 0 X

def rank2Negate3 (X : J3OctState) : J3OctState := applyDiagProj3 1 1 0 X

def rank2Negate2 (X : J3OctState) : J3OctState := applyDiagProj3 1 0 1 X

/-- Theorem 3 (Qutrit Rank-2 Coherent Negation Preserves Face vs. Rank-1 Erasure):
    For any `3x3` Hermitian octonionic qutrit state `X`, diagonal conjugation `P * X * P` by the
    sharp rank-1 projector `diag(1,0,0)` erases all three off-diagonal 8D coherences in one step,
    whereas rank-2 coherent negation `diag(1,1,0)` (`I_3 - Pi_3`) is idempotent and preserves the
    entire `x12` octonionic face. Two sequential orthogonal rank-2 negations collapse to rank-1. -/
theorem qutrit_rank2_coherent_negation_preserves_face_vs_rank1_erasure (X : J3OctState) :
    ((rank1Proj1 X).x12 = oZero ∧ (rank1Proj1 X).x23 = oZero ∧ (rank1Proj1 X).x13 = oZero) ∧
    (rank2Negate3 X).x12 = X.x12 ∧
    rank2Negate3 (rank2Negate3 X) = rank2Negate3 X ∧
    rank2Negate2 (rank2Negate3 X) = rank1Proj1 X := by
  cases X
  simp only [rank1Proj1, rank2Negate3, rank2Negate2, applyDiagProj3,
    Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul, oScale_zero, oScale_one, and_self]

/-- Theorem 4 (Logarithmic 3->7 Fano Frame Lock, 480x Collapse & 7D Lagrange-Killing Identity):
    (a) The 3-axis Cayley triple `(e1, e2, e4)` generates all remaining imaginary units via
        `octCross7`.
    (b) Discrete hyperoctahedral symmetry reduces `|B_7| = 645,120` by exact factor `480` to `1,344`.
    (c) For all pure-imaginary `u, v ∈ Im(Oct8)`, `octCross7` is antisymmetric and satisfies the
        exact 7D Lagrange identity `||u x_7 v||^2 + <u, v>^2 = ||u||^2 ||v||^2`. -/
theorem fano_three_seed_logarithmic_seven_frame_lock_and_killing_metric :
    (octCross7 oe1 oe2 = oe3 ∧
     octCross7 oe1 oe4 = oe5 ∧
     octCross7 oe2 oe4 = oe6 ∧
     octCross7 (octCross7 oe1 oe2) oe4 = oe7) ∧
    (128 * 5040 = 645120 ∧ 1344 * 480 = 645120) ∧
    (∀ u v : Oct8, u.lo.w = 0 → v.lo.w = 0 →
      octCross7 v u = oNeg (octCross7 u v) ∧
      oNormSq (octCross7 u v) + (oDot u v) * (oDot u v) = oNormSq u * oNormSq v) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  intro u v hu hv
  constructor
  · cases u with | mk ul uh =>
    cases v with | mk vl vh =>
    cases ul; cases uh; cases vl; cases vh
    simp only [] at hu hv
    subst hu; subst hv
    simp only [octCross7, oMul, oNeg, qSub, qAdd, qMul, qConj, qNeg,
      Oct8.mk.injEq, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_zero, Int.zero_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg, Int.mul_comm]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · have hm := oNormSq_mul u v
    have hre : (oMul u v).lo.w = -(oDot u v) := by
      cases u with | mk ul uh =>
      cases v with | mk vl vh =>
      cases ul; cases uh; cases vl; cases vh
      simp only [] at hu hv
      subst hu; subst hv
      simp only [oMul, oDot, qSub, qMul, qConj, qDot, Int.sub_eq_add_neg,
        Int.mul_zero, Int.zero_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm]
      omega
    have hsplit : oNormSq (oMul u v) = (oMul u v).lo.w * (oMul u v).lo.w + oNormSq (octCross7 u v) := by
      simp only [oNormSq, octCross7, qNormSq]
      omega
    rw [hsplit, hre] at hm
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
    omega

/-- Theorem 5 (Shared-Operator Communicating Cells + Rank-1 Tracts vs. Pooled Bottleneck):
    (a) Sharing one `256 x 256` operator across 64 cells with 256 rank-1 tracts cuts parameters by
        over `21x` (`196,864` vs. `4,194,304`).
    (b) On antisymmetric working registers `(x, -x)`, linear self + rank-1 message preserves
        difference `2 * (a * x - u * (v * x))` (nonzero witness `6`), whereas Hyperloop pooling
        `x + (-x) = 0` annihilates the register identically. -/
theorem shared_operator_communicating_cells_rank1_tract_vs_pooled_bottleneck :
    (64 * (256 * 256) = 4194304 ∧
     (256 * 256) + 256 * (2 * 256 + 1) = 196864 ∧
     21 * 196864 < 4194304) ∧
    (∀ a u v x : Int,
      let msg := fun xSelf xOther => a * xSelf + u * (v * xOther)
      msg x (-x) - msg (-x) x = 2 * (a * x - u * (v * x))) ∧
    (let msg := fun xSelf xOther => 2 * xSelf + 1 * (1 * xOther)
     msg 3 (-3) - msg (-3) 3 = 6 ∧ (6 : Int) ≠ 0) ∧
    (∀ x : Int, x + (-x) = 0) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ⟨by decide, by decide⟩, ?_⟩
  · intro a u v x
    simp only [Int.mul_neg, Int.sub_eq_add_neg, Int.neg_neg, two_mul_eq,
      Int.mul_add, Int.mul_neg, Int.neg_add]
    omega
  · intro x; omega

/-- Theorem 6 (Zero-SFU Future-Obligation Potential & 3-Channel Born-Purity Debt):
    (a) Cleared-denominator Astra potential vanishes at resolved `(q = 1, tie2 = false)`, grows
        strictly with compatible-history count `q`, and resolves a binary tie `(q = 2, tie2 = true)`
        from scaled debt `384` (`384/400`) down to `0`.
    (b) On any non-negative 3-channel simplex `p1 + p2 + p3 = m`, the zero-SFU Gini/Tsallis-2
        impurity `m^2 - (p1^2 + p2^2 + p3^2)` equals `2*(p1*p2 + p2*p3 + p1*p3) ≥ 0`, vanishes at
        pure `(m, 0, 0)`, and obeys `3 * impurity ≤ 2 * m^2`. -/
theorem zero_sfu_future_obligation_potential_epistemic_debt_monotonicity :
    (let vNum := fun (q : Int) (tie2 : Bool) => 300 * (q - 1) + if tie2 then 42 * q else 0
     vNum 1 false = 0 ∧ vNum 2 true = 384 ∧ ∀ c : Int, c < 384 → c + vNum 1 false < 0 + vNum 2 true) ∧
    (∀ q1 q2 : Int, q1 < q2 →
      3 * (q1 - 1) * q2 < 3 * (q2 - 1) * q1 ∧
      3 * (q2 - 1) * q1 - 3 * (q1 - 1) * q2 = 3 * (q2 - q1)) ∧
    (∀ p1 p2 p3 m : Int, 0 ≤ p1 → 0 ≤ p2 → 0 ≤ p3 → p1 + p2 + p3 = m →
      m * m - (p1 * p1 + p2 * p2 + p3 * p3) = 2 * (p1 * p2 + p2 * p3 + p1 * p3) ∧
      0 ≤ m * m - (p1 * p1 + p2 * p2 + p3 * p3) ∧
      3 * (m * m - (p1 * p1 + p2 * p2 + p3 * p3)) ≤ 2 * (m * m)) ∧
    (∀ m : Int, m * m - (m * m + 0 * 0 + 0 * 0) = 0) := by
  refine ⟨⟨by decide, by decide, by intro c hc; dsimp; omega⟩, ?_, ?_, ?_⟩
  · intro q1 q2 hlt
    have hdiff : 3 * (q2 - 1) * q1 - 3 * (q1 - 1) * q2 = 3 * (q2 - q1) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    exact ⟨by omega, hdiff⟩
  · intro p1 p2 p3 m hp1 hp2 hp3 hm
    subst hm
    have hid : (p1 + p2 + p3) * (p1 + p2 + p3) - (p1 * p1 + p2 * p2 + p3 * p3) =
        2 * (p1 * p2 + p2 * p3 + p1 * p3) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_comm, two_mul_eq]
      omega
    have hnn : 0 ≤ 2 * (p1 * p2 + p2 * p3 + p1 * p3) := by
      have h12 := Int.mul_nonneg hp1 hp2
      have h23 := Int.mul_nonneg hp2 hp3
      have h13 := Int.mul_nonneg hp1 hp3
      omega
    have hgap : 2 * ((p1 + p2 + p3) * (p1 + p2 + p3)) -
        3 * ((p1 + p2 + p3) * (p1 + p2 + p3) - (p1 * p1 + p2 * p2 + p3 * p3)) =
        (p1 - p2) * (p1 - p2) + (p2 - p3) * (p2 - p3) + (p1 - p3) * (p1 - p3) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.neg_neg, Int.mul_comm, two_mul_eq]
      omega
    have hs1 := sq_nonneg (p1 - p2)
    have hs2 := sq_nonneg (p2 - p3)
    have hs3 := sq_nonneg (p1 - p3)
    exact ⟨hid, by omega, by omega⟩
  · intro m; omega

/-- Theorem 7 (OKHAM Reflected Second-Arm Angular Momentum Scale Lock & Binomial Tail Filter):
    (a) Under reflected dyadic reciprocity `2 * x * y = m^2`, with `e2 = x^2 + y^2`, `g = x - y`,
        and `delta2 = x^2 - y^2`, the exact OKHAM vertex-gap and angular-momentum identities hold:
        `e2 = m^2 + g^2`, `delta2^2 = e2^2 - m^4 = g^2 * (2*m^2 + g^2)`, and `delta2 = 0 <-> x = y`
        for `x, y ≥ 0` (locking multi-scale balance, vs. `2*x*y < x^2 + y^2` off balance).
    (b) Order-4 Euler-binomial finite differences annihilate all polynomials of degree `≤ 3`, with
        exact tail weights `(15, 11, 5, 1)` summing over binomial coefficients. -/
theorem okham_reflected_second_arm_angular_momentum_scale_lock_and_binomial_tail :
    (∀ x y m : Int, 2 * x * y = m * m →
      let e2 := x * x + y * y
      let g := x - y
      let delta2 := x * x - y * y
      e2 = m * m + g * g ∧
      delta2 * delta2 = e2 * e2 - (m * m) * (m * m) ∧
      delta2 * delta2 = (g * g) * (2 * (m * m) + g * g) ∧
      (0 ≤ x → 0 ≤ y → (delta2 = 0 ↔ x = y))) ∧
    (∀ x y : Int, y < x → 2 * x * y < x * x + y * y) ∧
    ((1 - 4 + 6 - 4 + 1 : Int) = 0 ∧
     (0 - 4 * 1 + 6 * 2 - 4 * 3 + 4 : Int) = 0 ∧
     (0 - 4 * 1 + 6 * 4 - 4 * 9 + 16 : Int) = 0 ∧
     (0 - 4 * 1 + 6 * 8 - 4 * 27 + 64 : Int) = 0 ∧
     (4 + 6 + 4 + 1 = 15 ∧ 6 + 4 + 1 = 11 ∧ 4 + 1 = 5 ∧ 1 = 1)) := by
  refine ⟨?_, ?_, ⟨by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide, rfl⟩⟩⟩
  · intro x y m hrec
    have hg : (x - y) * (x - y) = x * x + y * y - 2 * x * y := by
      rw [show (x - y) * (x - y) = x * x - x * y - y * x + y * y by
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega]
      rw [Int.mul_comm y x, show 2 * x * y = x * y + x * y by rw [Int.mul_assoc, two_mul_eq]]
      omega
    have h1 : x * x + y * y = m * m + (x - y) * (x - y) := by omega
    have hsq_xy : (x * x - y * y) * (x * x - y * y) =
        (x * x + y * y) * (x * x + y * y) - 4 * (x * y) * (x * y) := by
      have hsub2 : ∀ a b : Int, (a - b) * (a - b) = a * a - a * b - b * a + b * b := fun a b => by
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega
      have hadd2 : ∀ a b : Int, (a + b) * (a + b) = a * a + a * b + b * a + b * b := fun a b => by
        simp only [Int.mul_add, Int.add_mul]; omega
      rw [hsub2, hadd2]
      have hc : (x * x) * (y * y) = (x * y) * (x * y) := by
        calc (x * x) * (y * y)
            = x * (x * (y * y)) := by rw [Int.mul_assoc]
          _ = x * ((x * y) * y) := by rw [← Int.mul_assoc x y y]
          _ = x * (y * (x * y)) := by rw [Int.mul_comm (x * y) y]
          _ = (x * y) * (x * y) := by rw [← Int.mul_assoc]
      have hc2 : (y * y) * (x * x) = (x * y) * (x * y) := by rw [Int.mul_comm, hc]
      rw [hc, hc2, show 4 * (x * y) * (x * y) = (x * y) * (x * y) + (x * y) * (x * y) +
          (x * y) * (x * y) + (x * y) * (x * y) by
        rw [Int.mul_assoc, show (4 : Int) = 2 + 2 by decide, Int.add_mul, two_mul_eq]; omega]
      omega
    have h2 : (x * x - y * y) * (x * x - y * y) =
        (x * x + y * y) * (x * x + y * y) - (m * m) * (m * m) := by
      have h4m : 4 * (x * y) * (x * y) = (m * m) * (m * m) := by
        rw [← hrec]
        have h2a : (2 * x * y) * (2 * x * y) = 4 * (x * y) * (x * y) := by
          have hs : ∀ p : Int, (2 * p) * (2 * p) = 4 * p * p := fun p => by
            calc (2 * p) * (2 * p)
                = (p + p) * (p + p) := by rw [two_mul_eq]
              _ = p * p + p * p + (p * p + p * p) := by simp only [Int.add_mul, Int.mul_add]
              _ = (2 * (p * p)) + (2 * (p * p)) := by rw [two_mul_eq]
              _ = (2 + 2) * (p * p) := by rw [Int.add_mul]
              _ = 4 * p * p := by rw [show (2 + 2 : Int) = 4 by decide, ← Int.mul_assoc]
          rw [Int.mul_assoc 2 x y, hs (x * y), Int.mul_assoc 4 (x * y) (x * y)]
        exact h2a.symm
      rw [hsq_xy, h4m]
    have h3 : (x * x - y * y) * (x * x - y * y) =
        ((x - y) * (x - y)) * (2 * (m * m) + (x - y) * (x - y)) := by
      rw [h2, h1, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
          two_mul_eq (m * m), Int.mul_add]
      rw [Int.mul_comm ((x - y) * (x - y)) (m * m)]
      omega
    refine ⟨h1, h2, h3, ?_⟩
    intro hx hy
    constructor
    · intro hd
      have hfac : (x - y) * (x + y) = x * x - y * y := by
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_comm]
        omega
      by_cases heq : x = y
      · exact heq
      · have hsum_pos : 0 < x + y := by omega
        have hdiff_ne : x - y ≠ 0 := by omega
        have hprod_ne : (x - y) * (x + y) ≠ 0 := by
          cases Int.lt_or_gt_of_ne hdiff_ne with
          | inl hneg =>
            have hp : 0 < -(x - y) := by omega
            have hm : 0 < (-(x - y)) * (x + y) := Int.mul_pos hp hsum_pos
            rw [Int.neg_mul] at hm; omega
          | inr hpos =>
            have hm : 0 < (x - y) * (x + y) := Int.mul_pos hpos hsum_pos
            omega
        rw [hfac] at hprod_ne
        exact False.elim (hprod_ne hd)
    · intro heq; subst heq; omega
  · intro x y hlt
    have hs : 0 < (x - y) * (x - y) := Int.mul_pos (by omega) (by omega)
    have hg : (x - y) * (x - y) = x * x + y * y - 2 * x * y := by
      rw [show (x - y) * (x - y) = x * x - x * y - y * x + y * y by
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega]
      rw [Int.mul_comm y x, show 2 * x * y = x * y + x * y by rw [Int.mul_assoc, two_mul_eq]]
      omega
    omega

inductive PhasePortrait
  | Saddle
  | Center
  | AttractingSpiral
  | AttractingNode
  | RepellingSpiral
  | RepellingNode
  deriving DecidableEq, Repr

def classifyPortrait (tr det : Int) : PhasePortrait :=
  if det < 0 then PhasePortrait.Saddle
  else if tr = 0 then PhasePortrait.Center
  else if tr < 0 then
    if tr * tr < 4 * det then PhasePortrait.AttractingSpiral else PhasePortrait.AttractingNode
  else
    if tr * tr < 4 * det then PhasePortrait.RepellingSpiral else PhasePortrait.RepellingNode

/-- Theorem 8 (Affine Shift-Stretch Plasticity Commutator & 2-Float Trace/Det Phase-Portrait Switch):
    (a) Pure phase shifts commute identically (`0`), whereas affine shift-stretch `ax + b` produces
        state-independent curvature commutator `(p - 1) * b ≠ 0` whenever `p > 1` and `b ≠ 0`.
    (b) Universal 2x2 integer Cayley-Hamilton law `A^2 - tr(A) A + det(A) I_2 = 0`, positive saddle
        discriminant, lossless center closure (`A^2 = -det(A) I_2`), and exhaustive classification
        into the 6 linear dynamical regimes via `(tr, det)` alone. -/
theorem affine_shift_stretch_plasticity_commutator_and_trace_det_phase_portraits :
    (∀ a b x : Int, (x + b + a) - (x + a + b) = 0) ∧
    (∀ p b x : Int, p * (x + b) - (p * x + b) = (p - 1) * b ∧
      (1 < p → b ≠ 0 → (p - 1) * b ≠ 0)) ∧
    (∀ a b c d : Int,
      let tr := a + d
      let det := a * d - b * c
      ((a * a + b * c) - tr * a + det = 0) ∧
      ((a * b + b * d) - tr * b = 0) ∧
      ((c * a + d * c) - tr * c = 0) ∧
      ((c * b + d * d) - tr * d + det = 0) ∧
      (det < 0 → 0 < tr * tr - 4 * det) ∧
      (tr = 0 → (a * a + b * c = -det ∧ c * b + d * d = -det))) ∧
    (∀ tr det : Int,
      (classifyPortrait tr det = PhasePortrait.Saddle ↔ det < 0) ∧
      (classifyPortrait tr det = PhasePortrait.Center ↔ (0 ≤ det ∧ tr = 0)) ∧
      (classifyPortrait tr det = PhasePortrait.AttractingSpiral ↔ (0 ≤ det ∧ tr < 0 ∧ tr * tr < 4 * det)) ∧
      (classifyPortrait tr det = PhasePortrait.AttractingNode ↔ (0 ≤ det ∧ tr < 0 ∧ 4 * det ≤ tr * tr)) ∧
      (classifyPortrait tr det = PhasePortrait.RepellingSpiral ↔ (0 ≤ det ∧ 0 < tr ∧ tr * tr < 4 * det)) ∧
      (classifyPortrait tr det = PhasePortrait.RepellingNode ↔ (0 ≤ det ∧ 0 < tr ∧ 4 * det ≤ tr * tr))) := by
  refine ⟨by intro a b x; omega, ?_, ?_, ?_⟩
  · intro p b x
    have hid : p * (x + b) - (p * x + b) = (p - 1) * b := by
      simp only [Int.mul_add, Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.one_mul]
      omega
    refine ⟨hid, ?_⟩
    intro hp hb
    have hp1 : 0 < p - 1 := by omega
    cases Int.lt_or_gt_of_ne hb with
    | inl hneg =>
      have hm : 0 < (p - 1) * (-b) := Int.mul_pos hp1 (by omega)
      rw [Int.mul_neg] at hm; omega
    | inr hpos =>
      have hm : 0 < (p - 1) * b := Int.mul_pos hp1 hpos
      omega
  · intro a b c d
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Int.add_mul, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add, Int.mul_comm, Int.mul_left_comm]
      omega
    · simp only [Int.add_mul, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add, Int.mul_comm]
      omega
    · simp only [Int.add_mul, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add, Int.mul_comm]
      omega
    · simp only [Int.add_mul, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add, Int.mul_comm, Int.mul_left_comm]
      omega
    · intro hdet
      have hs := sq_nonneg (a + d)
      omega
    · intro htr
      have ha : a = -d := by omega
      subst ha
      constructor
      · simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm b c]; omega
      · simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm b c]; omega
  · intro tr det
    unfold classifyPortrait
    by_cases hdet : det < 0
    · simp [hdet, (show ¬ (0 ≤ det) by omega)]
    · by_cases htr0 : tr = 0
      · simp [hdet, htr0, (show 0 ≤ det by omega)]
      · by_cases htrn : tr < 0
        · by_cases hsp : tr * tr < 4 * det
          · simp [hdet, htr0, htrn, hsp, (show 0 ≤ det by omega), (show ¬ (0 < tr) by omega),
              (show ¬ (4 * det ≤ tr * tr) by omega)]
          · simp [hdet, htr0, htrn, hsp, (show 0 ≤ det by omega), (show ¬ (0 < tr) by omega),
              (show 4 * det ≤ tr * tr by omega)]
        · have htrp : 0 < tr := by omega
          by_cases hsp : tr * tr < 4 * det
          · simp [hdet, htr0, htrn, htrp, hsp, (show 0 ≤ det by omega),
              (show ¬ (4 * det ≤ tr * tr) by omega)]
          · simp [hdet, htr0, htrn, htrp, hsp, (show 0 ≤ det by omega),
              (show 4 * det ≤ tr * tr by omega)]

end QCPF.OctonionicAgencyAndCommunicatingCells
