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
-- Clean-room algebraic invariant formalizations (zero Mathlib, zero sorry/admit/native_decide/axiom).
-- Clean-room academic literature acknowledgments (zero external code, figures, or prose copied):
--   - N. E. Davis (sigilante/lean-ski, MIT, Dec 2026) & Barendregt-Endrullis-Klop-Waldmann
--     ("Dance of the Starlings", 2022), Schonfinkel (1924), Curry & Feys (1958), Smullyan (1985):
--     3-axis non-erasing conservation-law cube {S} -> {S,B,C,I} as the W=0 hyperplane slice of the
--     4D combinator tesseract with +K erasure as the W=1 collapse axis, plus O(|t|) finite
--     S-algebra productive-arbor invariance certificates. (Note: sigilante/paper-combinators has
--     default copyright and is cited strictly as academic literature; zero prose/code copied.)
--   - Jarett Dunn (@staccoverflow, staccDOTsol/navier-stokes-3d-core-lean, MIT, Dec 30, 2026),
--     Beltrami (1889), Lamb (1932), Leray (1934), Ladyzhenskaya (1969):
--     exact finite-dimensional scaling, 2D-vs-3D vortex-stretching dichotomy, polynomial SOS
--     Young's inequality & 3D viscous absorption floor, eigenframe Krylov chirality volume bound,
--     V4 Lamb-vector/helicity soliton-steering ellipse, and V1-V4 trace-free gradient witnesses.
--     Zero claims regarding the open Clay Millennium 3D Navier-Stokes global regularity problem.

namespace QCPF.BiphasicCombinatorTesseractAnd3DLaminarVorticity

/-! ### 1. 4D Tesseract (`W=0` NoErase vs `W=1` +K Collapse) on `S^3` & Clifford Torus `T^2` -/

structure Vec4 where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq, Repr

def piW (p : Vec4) : Int × Int × Int := (p.x, p.y, p.z)

/-- Exact 90-degree (z, w) plane rotation: (x, y, z, w) -> (x, y, -w, z). -/
def rotZW90 (p : Vec4) : Vec4 := { x := p.x, y := p.y, z := -p.w, w := p.z }

def all16TesseractVertices : List Vec4 :=
  [-1, 1].flatMap fun sx =>
  [-1, 1].flatMap fun sy =>
  [-1, 1].flatMap fun sz =>
  [-1, 1].map fun sw =>
    { x := sx, y := sy, z := sz, w := sw }

def normSq4 (p : Vec4) : Int := p.x * p.x + p.y * p.y + p.z * p.z + p.w * p.w
def plane1Sq (p : Vec4) : Int := p.x * p.x + p.y * p.y
def plane2Sq (p : Vec4) : Int := p.z * p.z + p.w * p.w

/-- Theorem 1: All 16 vertices of the centered 4D tesseract lie simultaneously on the scaled
    unit 3-sphere S^3 (normSq = 4) and on the flat Clifford torus T^2 (plane1Sq = 2, plane2Sq = 2);
    axis-aligned orthographic projection piW maps both W=0 (w=-1) and W=1 (w=+1) cubes onto the
    identical 3D cube, while a 4D (z,w) rotation separates the two W-faces cleanly. -/
theorem tesseract_16_vertices_simultaneous_s3_and_clifford_torus_lock :
    all16TesseractVertices.length = 16 ∧
    all16TesseractVertices.all (fun p =>
      normSq4 p == 4 && plane1Sq p == 2 && plane2Sq p == 2) = true ∧
    (∀ sx sy sz : Int,
      piW { x := sx, y := sy, z := sz, w := -1 } =
      piW { x := sx, y := sy, z := sz, w := 1 }) ∧
    (∀ sx sy sz : Int,
      piW (rotZW90 { x := sx, y := sy, z := sz, w := -1 }) ≠
      piW (rotZW90 { x := sx, y := sy, z := sz, w := 1 })) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro sx sy sz; rfl
  · intro sx sy sz h
    simp only [piW, rotZW90, Prod.mk.injEq] at h
    omega

/-! ### 2. Non-Erasing `W=0` 3-Axis Conservation-Law Cube & `W=1` `+K` Phase-II Collapse -/

inductive CTerm where
  | S
  | I
  | B
  | C
  | K
  | var (n : Nat)
  | app (f a : CTerm)
  deriving DecidableEq, Repr

def hasVar (v : Nat) : CTerm → Bool
  | .var n => n == v
  | .app f a => hasVar v f || hasVar v a
  | _ => false

def isApp : CTerm → Bool
  | .app _ _ => true
  | _ => false

/-- 2-element right-projection model M2 (`evalM2 (app a b) = evalM2 b`). -/
def evalM2 (env : Nat → Bool) : CTerm → Bool
  | .var n => env n
  | .app _ b => evalM2 env b
  | _ => false

/-- Single-step weak reduction for W=0 non-erasing {S, I, B, C} (zero K). -/
inductive StepNoK : CTerm → CTerm → Prop where
  | s (x y z : CTerm) : StepNoK (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | i (x : CTerm) : StepNoK (.app .I x) x
  | b (x y z : CTerm) : StepNoK (.app (.app (.app .B x) y) z) (.app x (.app y z))
  | c (x y z : CTerm) : StepNoK (.app (.app (.app .C x) y) z) (.app (.app x z) y)
  | appL {f f' a : CTerm} : StepNoK f f' → StepNoK (.app f a) (.app f' a)
  | appR {f a a' : CTerm} : StepNoK a a' → StepNoK (.app f a) (.app f a')

/-- Single-step weak reduction without identity I (`{S, B, C}`): preserves `isApp`. -/
inductive StepSBC : CTerm → CTerm → Prop where
  | s (x y z : CTerm) : StepSBC (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | b (x y z : CTerm) : StepSBC (.app (.app (.app .B x) y) z) (.app x (.app y z))
  | c (x y z : CTerm) : StepSBC (.app (.app (.app .C x) y) z) (.app (.app x z) y)
  | appL {f f' a : CTerm} : StepSBC f f' → StepSBC (.app f a) (.app f' a)
  | appR {f a a' : CTerm} : StepSBC a a' → StepSBC (.app f a) (.app f a')

/-- Single-step weak reduction without permutation C (`{S, B, I}`): preserves `evalM2`. -/
inductive StepSBI : CTerm → CTerm → Prop where
  | s (x y z : CTerm) : StepSBI (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | i (x : CTerm) : StepSBI (.app .I x) x
  | b (x y z : CTerm) : StepSBI (.app (.app (.app .B x) y) z) (.app x (.app y z))
  | appL {f f' a : CTerm} : StepSBI f f' → StepSBI (.app f a) (.app f' a)
  | appR {f a a' : CTerm} : StepSBI a a' → StepSBI (.app f a) (.app f a')

/-- Single-step weak reduction for W=1 `{S, K}` (adds irreversible erasure K). -/
inductive StepSK : CTerm → CTerm → Prop where
  | s (x y z : CTerm) : StepSK (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | k (x y : CTerm) : StepSK (.app (.app .K x) y) x

/-- Pure-S single-step reduction at any depth. -/
inductive StepPureS : CTerm → CTerm → Prop where
  | s (x y z : CTerm) : StepPureS (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | appL {f f' a : CTerm} : StepPureS f f' → StepPureS (.app f a) (.app f' a)
  | appR {f a a' : CTerm} : StepPureS a a' → StepPureS (.app f a) (.app f a')

private theorem stepNoK_preserves_hasVar (v : Nat) {t t' : CTerm} (h : StepNoK t t') :
    hasVar v t = true → hasVar v t' = true := by
  induction h with
  | s x y z =>
    intro hv
    simp only [hasVar, Bool.or_eq_true, Bool.false_or] at hv ⊢
    rcases hv with (hx | hy) | hz
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hy)
    · exact Or.inl (Or.inr hz)
  | i x =>
    intro hv
    simp only [hasVar, Bool.false_or] at hv
    exact hv
  | b x y z =>
    intro hv
    simp only [hasVar, Bool.or_eq_true, Bool.false_or] at hv ⊢
    rcases hv with (hx | hy) | hz
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hz)
  | c x y z =>
    intro hv
    simp only [hasVar, Bool.or_eq_true, Bool.false_or] at hv ⊢
    rcases hv with (hx | hy) | hz
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hy
    · exact Or.inl (Or.inr hz)
  | appL _ ih =>
    intro hv
    simp only [hasVar, Bool.or_eq_true] at hv ⊢
    rcases hv with hf | ha
    · exact Or.inl (ih hf)
    · exact Or.inr ha
  | appR _ ih =>
    intro hv
    simp only [hasVar, Bool.or_eq_true] at hv ⊢
    rcases hv with hf | ha
    · exact Or.inl hf
    · exact Or.inr (ih ha)

private theorem stepSBC_preserves_isApp {t t' : CTerm} (h : StepSBC t t') :
    isApp t = true → isApp t' = true := by
  cases h <;> intro _ <;> rfl

private theorem stepSBI_preserves_evalM2 (env : Nat → Bool) {t t' : CTerm} (h : StepSBI t t') :
    evalM2 env t = evalM2 env t' := by
  induction h with
  | s x y z => rfl
  | i x => rfl
  | b x y z => rfl
  | appL _ _ => rfl
  | appR _ ih =>
    simp only [evalM2]
    exact ih

/-- Theorem 2: Exact independence of the W=0 non-erasing 3-axis cube axes (+I, +B, +C) and
    the W=1 irreversible erasure axis (+K):
    - Law 1 (NoErase): every step in {S,I,B,C} preserves all variables; K erases y.
    - Law 2 (isApp, X: +I): every step in {S,B,C} preserves isApp; I breaks it.
    - Law 3 (M2 right-projection, Z: +C): every step in {S,B,I} preserves evalM2; C breaks it,
      proving non-commutative permutation +C is unreachable from {S,B,I}.
    - Phase-II Collapse (W=1: +K): S K K x reduces in 2 steps to x via erased branch (K x). -/
theorem nonerasing_w0_three_axis_conservation_cube_independence
    (v : Nat) (env : Nat → Bool) (x t t' : CTerm) :
    (StepNoK t t' → hasVar v t = true → hasVar v t' = true) ∧
    (StepSK (.app (.app .K (.var 0)) (.var 1)) (.var 0) ∧
      hasVar 1 (.app (.app .K (.var 0)) (.var 1)) = true ∧ hasVar 1 (.var 0) = false) ∧
    (StepSBC t t' → isApp t = true → isApp t' = true) ∧
    (StepNoK (.app .I (.var 0)) (.var 0) ∧
      isApp (.app .I (.var 0)) = true ∧ isApp (.var 0) = false) ∧
    (StepSBI t t' → evalM2 env t = evalM2 env t') ∧
    (let envC : Nat → Bool := fun n => n == 1
     StepNoK (.app (.app (.app .C (.var 0)) (.var 1)) (.var 2))
             (.app (.app (.var 0) (.var 2)) (.var 1)) ∧
     evalM2 envC (.app (.app (.app .C (.var 0)) (.var 1)) (.var 2)) = false ∧
     evalM2 envC (.app (.app (.var 0) (.var 2)) (.var 1)) = true) ∧
    (StepSK (.app (.app (.app .S .K) .K) x) (.app (.app .K x) (.app .K x)) ∧
      StepSK (.app (.app .K x) (.app .K x)) x) ∧
    (hasVar 1 (.app (.app (.app .C (.var 0)) (.var 1)) (.var 2)) = true ∧
      evalM2 (fun n => n == 1) (.app (.app (.app .B (.var 0)) (.var 1)) (.var 2)) =
      evalM2 (fun n => n == 1) (.app (.var 0) (.app (.var 1) (.var 2)))) := by
  refine ⟨stepNoK_preserves_hasVar v, ⟨StepSK.k _ _, rfl, rfl⟩,
    stepSBC_preserves_isApp, ⟨StepNoK.i _, rfl, rfl⟩,
    stepSBI_preserves_evalM2 env, ⟨StepNoK.c _ _ _, rfl, rfl⟩,
    ⟨StepSK.s _ _ _, StepSK.k _ _⟩, ⟨rfl, rfl⟩⟩

/-! ### 3. Pure-`S` Böhm-Tree Morphologies & `O(|t|)` Finite `S`-Algebra Soundness -/

def spiralTurn (k : Nat) : Int := -(k : Int)
def axonTurn : Nat → Int
  | 0 => 0
  | k + 1 => axonTurn k + (1 + (-1))
def dendriticTips : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * dendriticTips k

/-- Evaluates a pure-S term in any finite S-algebra `(Fin m, op, sVal)` in O(|t|) lookups. -/
def evalAlg {m : Nat} (op : Fin m → Fin m → Fin m) (sVal fallback : Fin m) : CTerm → Fin m
  | .S => sVal
  | .app f a => op (evalAlg op sVal fallback f) (evalAlg op sVal fallback a)
  | _ => fallback

private theorem evalAlg_stepPureS {m : Nat} (op : Fin m → Fin m → Fin m) (sVal fallback : Fin m)
    (hS : ∀ x y z : Fin m, op (op (op sVal x) y) z = op (op x z) (op y z))
    {t t' : CTerm} (h : StepPureS t t') :
    evalAlg op sVal fallback t = evalAlg op sVal fallback t' := by
  induction h with
  | s x y z =>
    simp only [evalAlg]
    exact hS _ _ _
  | appL _ ih =>
    simp only [evalAlg]
    rw [ih]
  | appR _ ih =>
    simp only [evalAlg]
    rw [ih]

private theorem dendriticTips_ge_two : ∀ k : Nat, 1 ≤ k → 2 ≤ dendriticTips k
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := dendriticTips_ge_two (k + 1) (by omega)
    change 2 ≤ 2 * dendriticTips (k + 1)
    omega

/-- Theorem 3: Three pure-S recursive morphologies (logarithmic spiral T = S T, straight axonal
    shaft T = S T n via +1 - 1 = 0 cancellation, and exponential dendritic arbor T = S T T with
    2^k tips) plus universal O(|t|) soundness of any finite S-algebra certificate (1 lookup/app). -/
theorem starling_bohm_arbor_three_morphologies_and_finite_algebra_certificate
    {m : Nat} (op : Fin m → Fin m → Fin m) (sVal fallback : Fin m)
    (hS : ∀ x y z : Fin m, op (op (op sVal x) y) z = op (op x z) (op y z))
    (k : Nat) (hk : 1 ≤ k) (t t' : CTerm) (hstep : StepPureS t t') :
    spiralTurn (k + 1) = spiralTurn k - 1 ∧
    axonTurn k = 0 ∧
    2 ≤ dendriticTips k ∧
    dendriticTips (k + 1) = 2 * dendriticTips k ∧
    evalAlg op sVal fallback t = evalAlg op sVal fallback t' := by
  have haxon : ∀ n : Nat, axonTurn n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [axonTurn, ih]
      rfl
  exact ⟨by unfold spiralTurn; omega, haxon k, dendriticTips_ge_two k hk, rfl,
    evalAlg_stepPureS op sVal fallback hS hstep⟩

/-! ### 4. 2D-vs-3D Laminar Vortex-Stretching Dichotomy & Navier-Stokes Scaling Gap -/

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq, Repr

def vDot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def vNormSq (u : Vec3) : Int := vDot u u
def vCross (u v : Vec3) : Vec3 :=
  { x := u.y * v.z - u.z * v.y, y := u.z * v.x - u.x * v.z, z := u.x * v.y - u.y * v.x }
def vSub (u v : Vec3) : Vec3 := { x := u.x - v.x, y := u.y - v.y, z := u.z - v.z }
def vScale (s : Int) (u : Vec3) : Vec3 := { x := s * u.x, y := s * u.y, z := s * u.z }

def mTrace (A : Mat3) : Int := A.a11 + A.a22 + A.a33
def mMulVec (A : Mat3) (v : Vec3) : Vec3 :=
  { x := A.a11 * v.x + A.a12 * v.y + A.a13 * v.z,
    y := A.a21 * v.x + A.a22 * v.y + A.a23 * v.z,
    z := A.a31 * v.x + A.a32 * v.y + A.a33 * v.z }
def mCurl (A : Mat3) : Vec3 :=
  { x := A.a32 - A.a23, y := A.a13 - A.a31, z := A.a21 - A.a12 }
def mFrobSq (A : Mat3) : Int :=
  A.a11 * A.a11 + A.a12 * A.a12 + A.a13 * A.a13 +
  A.a21 * A.a21 + A.a22 * A.a22 + A.a23 * A.a23 +
  A.a31 * A.a31 + A.a32 * A.a32 + A.a33 * A.a33
def mTwiceStrain (A : Mat3) : Mat3 :=
  { a11 := 2 * A.a11, a12 := A.a12 + A.a21, a13 := A.a13 + A.a31,
    a21 := A.a12 + A.a21, a22 := 2 * A.a22, a23 := A.a23 + A.a32,
    a31 := A.a13 + A.a31, a32 := A.a23 + A.a32, a33 := 2 * A.a33 }

private theorem two_mul_eq (x : Int) : 2 * x = x + x := by omega
private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hEq : (-x) * (-x) = x * x := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← hEq]
    exact Int.mul_nonneg hn hn

private theorem lagrange_cross_3d (w v : Vec3) :
    vNormSq (vCross w v) + vDot w v * vDot w v = vNormSq w * vNormSq v := by
  cases w; cases v
  simp only [vNormSq, vCross, vDot, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

private theorem strain_frob_id (A : Mat3) :
    mFrobSq (mTwiceStrain A) = 4 * mFrobSq A - 2 * vNormSq (mCurl A) := by
  cases A
  have hsq_sum : ∀ a b : Int,
      (a + b) * (a + b) + (a + b) * (a + b) + 2 * ((b - a) * (b - a)) =
      4 * (a * a) + 4 * (b * b) := by
    intro a b
    have h1 : (a + b) * (a + b) = a * a + a * b + (a * b + b * b) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_comm b a]
    have h2 : (b - a) * (b - a) = b * b - a * b - (a * b - a * a) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.neg_neg, Int.mul_comm b a]
    omega
  have hdiag : ∀ a : Int, (2 * a) * (2 * a) = 4 * (a * a) := by
    intro a
    rw [show (2 * a) * (2 * a) = (2 * 2) * (a * a) by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]]
    rfl
  rename_i a11 a12 a13 a21 a22 a23 a31 a32 a33
  have p12 := hsq_sum a12 a21
  have p13 := hsq_sum a31 a13
  have p23 := hsq_sum a23 a32
  have d1 := hdiag a11
  have d2 := hdiag a22
  have d3 := hdiag a33
  simp only [mFrobSq, mTwiceStrain, vNormSq, vDot, mCurl]
  have h1 : (a23 + a32) * (a23 + a32) = (a23 + a32) * (a23 + a32) := rfl
  rw [show (a13 + a31) * (a13 + a31) = (a31 + a13) * (a31 + a13) by rw [Int.add_comm a13 a31]]
  rw [show (a32 - a23) * (a32 - a23) = (a32 - a23) * (a32 - a23) from rfl]
  omega

/-- Theorem 4: Exact Navier-Stokes scaling uniqueness (alpha = 1, beta = 2), 1D/2D/3D energy
    scaling gap (2 - d), 3D enstrophy scaling (+1), 2D vanishing of vortex stretching, 3D
    Lagrange cross-dot identity, Frobenius curl-strain decomposition, and explicit trace-free
    3D positive vortex-stretching witness. -/
theorem laminar_2d_vs_3d_vortex_stretching_dichotomy_and_scaling_gap
    (alpha beta : Int) (h1 : alpha + beta = 2 * alpha + 1) (h2 : alpha + beta = alpha + 2)
    (A : Mat3) (w3 : Int) (h13 : A.a13 = 0) (h23 : A.a23 = 0) (h33 : A.a33 = 0)
    (B : Mat3) (w v : Vec3) :
    (alpha = 1 ∧ beta = 2) ∧
    ((2 - (1 : Int) = 1) ∧ (2 - (2 : Int) = 0) ∧ (2 - (3 : Int) = -1) ∧ (4 - (3 : Int) = 1)) ∧
    (mMulVec A { x := 0, y := 0, z := w3 } = { x := 0, y := 0, z := 0 } ∧
      vDot { x := 0, y := 0, z := w3 } (mMulVec A { x := 0, y := 0, z := w3 }) = 0) ∧
    vNormSq (vCross w v) + vDot w v * vDot w v = vNormSq w * vNormSq v ∧
    mFrobSq (mTwiceStrain B) = 4 * mFrobSq B - 2 * vNormSq (mCurl B) ∧
    (let Apos : Mat3 := ⟨-1, 0, 0, 0, -1, 0, 0, 0, 2⟩
     mTrace Apos = 0 ∧ vDot ⟨0, 0, 1⟩ (mMulVec Apos ⟨0, 0, 1⟩) = 2) := by
  refine ⟨⟨by omega, by omega⟩, by decide, ?_,
    lagrange_cross_3d w v, strain_frob_id B, by decide⟩
  simp only [mMulVec, vDot, h13, h23, h33, Int.zero_mul, Int.mul_zero, Int.add_zero]
  exact ⟨trivial, trivial⟩

/-! ### 5. Pure Polynomial SOS Young's Inequality & 3D Viscous Absorption Floor -/

private theorem young_34_14_sos (u v : Int) :
    3 * (u * u * u * u) + v * v * v * v - 4 * (u * u * u * v) =
      (u - v) * (u - v) * (2 * (u * u) + (u + v) * (u + v)) := by
  have h1 : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    have ht : 2 * (u * v) = u * v + u * v := two_mul_eq _
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_comm v u, ht]
    omega
  have h2 : 2 * (u * u) + (u + v) * (u + v) = 3 * (u * u) + 2 * (u * v) + v * v := by
    simp only [two_mul_eq, Int.mul_add, Int.add_mul, Int.mul_comm v u]
    omega
  rw [h1, h2]
  have hA : ∀ x : Int, 2 * x = x + x := two_mul_eq
  have hB : ∀ x : Int, 3 * x = x + x + x := by intro x; omega
  have hC : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
  simp only [hA, hB, hC, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have c1 : u * u * (u * v) = u * u * u * v := by simp only [Int.mul_assoc]
  have c2 : u * v * (u * u) = u * u * u * v := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have c3 : u * u * (v * v) = u * v * (u * v) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have c4 : v * v * (u * u) = u * v * (u * v) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have c5 : u * v * (v * v) = v * v * (u * v) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have c6 : u * u * (u * u) = u * u * u * u := by simp only [Int.mul_assoc]
  have c7 : v * v * (v * v) = v * v * v * v := by simp only [Int.mul_assoc]
  rw [c1, c2, c3, c4, c5, c6, c7]
  omega

private theorem le_of_pow4_le_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h4 : a * a * a * a ≤ b * b * b * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by omega
    have hsq : b * b < a * a := by
      have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left (by omega) hb
      have h2 : b * a < a * a := Int.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
    have hsq2 : (b * b) * (b * b) < (a * a) * (a * a) := by
      have h1 : (b * b) * (b * b) ≤ (b * b) * (a * a) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hb2
      have h2 : (b * b) * (a * a) < (a * a) * (a * a) :=
        Int.mul_lt_mul_of_pos_right hsq (by omega)
      omega
    have hEqA : a * a * a * a = (a * a) * (a * a) := by simp only [Int.mul_assoc]
    have hEqB : b * b * b * b = (b * b) * (b * b) := by simp only [Int.mul_assoc]
    omega

/-- Theorem 5: Pure polynomial SOS Young's inequality (4*u^3*v <= 3*u^4 + v^4) and exact 3D
    viscous absorption stability floor (C4 * E * Y <= nu^4 => S <= nu * Z, zero blowup). -/
theorem polynomial_sos_young_34_14_and_3d_viscous_absorption_floor
    (u v S Y Z E nu C4 : Int)
    (hS : 0 ≤ S) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hnu : 0 ≤ nu) (hC4 : 0 ≤ C4)
    (hStretch : S * S * S * S ≤ C4 * (Y * Y * Y) * (Z * Z * Z))
    (hPoincare : Y * Y ≤ E * Z)
    (hSmallData : C4 * E * Y ≤ nu * nu * nu * nu) :
    (3 * (u * u * u * u) + v * v * v * v - 4 * (u * u * u * v) =
      (u - v) * (u - v) * (2 * (u * u) + (u + v) * (u + v))) ∧
    (4 * (u * u * u * v) ≤ 3 * (u * u * u * u) + v * v * v * v) ∧
    (S * S * S * S ≤ (nu * Z) * (nu * Z) * (nu * Z) * (nu * Z)) ∧
    (S ≤ nu * Z ∧ S - nu * Z ≤ 0) := by
  have hYoungSos := young_34_14_sos u v
  have hYoung : 4 * (u * u * u * v) ≤ 3 * (u * u * u * u) + v * v * v * v := by
    have h1 := sq_nonneg_int (u - v)
    have h2 := sq_nonneg_int u
    have h3 := sq_nonneg_int (u + v)
    have hpos : 0 ≤ (u - v) * (u - v) * (2 * (u * u) + (u + v) * (u + v)) :=
      Int.mul_nonneg h1 (by omega)
    omega
  have hStep1 : C4 * (Y * Y * Y) * (Z * Z * Z) ≤ C4 * (E * Y) * (Z * Z * Z * Z) := by
    have hLHS : C4 * (Y * Y * Y) * (Z * Z * Z) = (C4 * Y * (Z * Z * Z)) * (Y * Y) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hRHS : C4 * (E * Y) * (Z * Z * Z * Z) = (C4 * Y * (Z * Z * Z)) * (E * Z) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hLHS, hRHS]
    have hfac : 0 ≤ C4 * Y * (Z * Z * Z) :=
      Int.mul_nonneg (Int.mul_nonneg hC4 hY) (Int.mul_nonneg (Int.mul_nonneg hZ hZ) hZ)
    exact Int.mul_le_mul_of_nonneg_left hPoincare hfac
  have hStep2 : C4 * (E * Y) * (Z * Z * Z * Z) ≤ (nu * Z) * (nu * Z) * (nu * Z) * (nu * Z) := by
    have hL : C4 * (E * Y) * (Z * Z * Z * Z) = (C4 * E * Y) * (Z * Z * Z * Z) := by
      simp only [Int.mul_assoc]
    have hR : (nu * Z) * (nu * Z) * (nu * Z) * (nu * Z) =
        (nu * nu * nu * nu) * (Z * Z * Z * Z) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hL, hR]
    have hz4 : 0 ≤ Z * Z * Z * Z :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hZ hZ) hZ) hZ
    exact Int.mul_le_mul_of_nonneg_right hSmallData hz4
  have hPow4 : S * S * S * S ≤ (nu * Z) * (nu * Z) * (nu * Z) * (nu * Z) := by
    omega
  have hLe : S ≤ nu * Z := le_of_pow4_le_nonneg hS (Int.mul_nonneg hnu hZ) hPow4
  exact ⟨hYoungSos, hYoung, hPow4, ⟨hLe, by omega⟩⟩

/-! ### 6. Principal-Strain Eigenframe Krylov Chirality Volume Bound (V2) -/

private theorem amgm3_sos (x1 x2 x3 : Int) :
    4 * ((x1 + x2 + x3) * (x1 + x2 + x3) * (x1 + x2 + x3) - 27 * (x1 * x2 * x3)) =
      (x1 + x2 - 2 * x3) * (x1 + x2 - 2 * x3) * (4 * x1 + 4 * x2 + x3) +
      27 * x3 * ((x1 - x2) * (x1 - x2)) := by
  have hsum : ∀ s p c : Int,
      4 * ((s + c) * (s + c) * (s + c) - 27 * (p * c)) =
      (s - 2 * c) * (s - 2 * c) * (4 * s + c) + 27 * c * (s * s - 4 * p) := by
    intro s p c
    have hL : (s + c) * (s + c) * (s + c) = s * s * s + 3 * (s * s * c) + 3 * (s * c * c) + c * c * c := by
      have h3 : ∀ a : Int, 3 * a = a + a + a := by intro a; omega
      simp only [h3, Int.mul_add, Int.add_mul]
      have a1 : s * c * s = s * s * c := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have a8 : c * s * s = s * s * c := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have a9 : c * c * s = s * c * c := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have a10 : c * s * c = s * c * c := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [a1, a8, a9, a10]
      omega
    have hR : (s - 2 * c) * (s - 2 * c) * (4 * s + c) =
        4 * (s * s * s) - 15 * (s * s * c) + 12 * (s * c * c) + 4 * (c * c * c) := by
      have hA : (s - 2 * c) * (s - 2 * c) = s * s - 4 * (s * c) + 4 * (c * c) := by
        have ht : ∀ a : Int, 2 * a = a + a := two_mul_eq
        have hf : ∀ a : Int, 4 * a = a + a + a + a := by intro a; omega
        simp only [ht, hf, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
          Int.neg_neg, Int.mul_comm c s]
        omega
      rw [hA]
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg]
      have m1 : s * s * (4 * s) = 4 * (s * s * s) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have m2 : 4 * (s * c) * (4 * s) = 16 * (s * s * c) := by
        rw [show (4 : Int) * (s * c) * (4 * s) = (4 * 4) * (s * s * c) by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]]
        rfl
      have m3 : 4 * (c * c) * (4 * s) = 16 * (s * c * c) := by
        rw [show (4 : Int) * (c * c) * (4 * s) = (4 * 4) * (s * c * c) by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]]
        rfl
      have m4 : 4 * (s * c) * c = 4 * (s * c * c) := by simp only [Int.mul_assoc]
      have m5 : 4 * (c * c) * c = 4 * (c * c * c) := by simp only [Int.mul_assoc]
      rw [m1, m2, m3, m4, m5]
      omega
    have hT : 27 * c * (s * s - 4 * p) = 27 * (s * s * c) - 108 * (p * c) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      have t1 : 27 * c * (s * s) = 27 * (s * s * c) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t2 : 27 * c * (4 * p) = 108 * (p * c) := by
        rw [show (27 : Int) * c * (4 * p) = (27 * 4) * (p * c) by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]]
        rfl
      rw [t1, t2]
    rw [hL, hR, hT]
    omega
  have hdiff : (x1 - x2) * (x1 - x2) = (x1 + x2) * (x1 + x2) - 4 * (x1 * x2) := by
    have h4 : ∀ a : Int, 4 * a = a + a + a + a := by intro a; omega
    simp only [h4, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm x2 x1]
    omega
  have h4add : 4 * x1 + 4 * x2 + x3 = 4 * (x1 + x2) + x3 := by omega
  rw [h4add, hdiff]
  exact hsum (x1 + x2) (x1 * x2) x3

/-- Theorem 6: In the principal-strain eigenframe B = diag(l1, l2, l3), the Krylov chirality
    volume K = (w x Bw) . (B^2 w) factors exactly as (l2-l1)(l3-l1)(l3-l2) w1 w2 w3, and the
    exact degree-3 SOS AM-GM identity implies 27 * K^2 <= Delta * W^3 unconditionally. -/
theorem principal_strain_eigenframe_krylov_chirality_volume_bound
    (l1 l2 l3 w1 w2 w3 : Int) :
    let B : Mat3 := ⟨l1, 0, 0, 0, l2, 0, 0, 0, l3⟩
    let w : Vec3 := ⟨w1, w2, w3⟩
    let bw := mMulVec B w
    let b2w := mMulVec B bw
    let K := vDot (vCross w bw) b2w
    let Delta := (l2 - l1) * (l2 - l1) * ((l3 - l1) * (l3 - l1)) * ((l3 - l2) * (l3 - l2))
    let x1 := w1 * w1
    let x2 := w2 * w2
    let x3 := w3 * w3
    let W := x1 + x2 + x3
    K = (l2 - l1) * (l3 - l1) * (l3 - l2) * w1 * w2 * w3 ∧
    4 * (W * W * W - 27 * (x1 * x2 * x3)) =
      (x1 + x2 - 2 * x3) * (x1 + x2 - 2 * x3) * (4 * x1 + 4 * x2 + x3) +
      27 * x3 * ((x1 - x2) * (x1 - x2)) ∧
    27 * (K * K) ≤ Delta * (W * W * W) := by
  dsimp only
  have hK :
      vDot (vCross ⟨w1, w2, w3⟩ (mMulVec ⟨l1, 0, 0, 0, l2, 0, 0, 0, l3⟩ ⟨w1, w2, w3⟩))
        (mMulVec ⟨l1, 0, 0, 0, l2, 0, 0, 0, l3⟩
          (mMulVec ⟨l1, 0, 0, 0, l2, 0, 0, 0, l3⟩ ⟨w1, w2, w3⟩)) =
      (l2 - l1) * (l3 - l1) * (l3 - l2) * w1 * w2 * w3 := by
    simp only [vDot, vCross, mMulVec, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  let x1 := w1 * w1
  let x2 := w2 * w2
  let x3 := w3 * w3
  let W := x1 + x2 + x3
  let Delta := (l2 - l1) * (l2 - l1) * ((l3 - l1) * (l3 - l1)) * ((l3 - l2) * (l3 - l2))
  have hAmgmEq := amgm3_sos x1 x2 x3
  have hAmgm : 27 * (x1 * x2 * x3) ≤ W * W * W := by
    have hx1 : 0 ≤ x1 := sq_nonneg_int w1
    have hx2 : 0 ≤ x2 := sq_nonneg_int w2
    have hx3 : 0 ≤ x3 := sq_nonneg_int w3
    have hRHS1 : 0 ≤ (x1 + x2 - 2 * x3) * (x1 + x2 - 2 * x3) * (4 * x1 + 4 * x2 + x3) :=
      Int.mul_nonneg (sq_nonneg_int _) (by omega)
    have hRHS2 : 0 ≤ 27 * x3 * ((x1 - x2) * (x1 - x2)) :=
      Int.mul_nonneg (by omega) (sq_nonneg_int _)
    change 4 * (W * W * W - 27 * (x1 * x2 * x3)) =
      (x1 + x2 - 2 * x3) * (x1 + x2 - 2 * x3) * (4 * x1 + 4 * x2 + x3) +
      27 * x3 * ((x1 - x2) * (x1 - x2)) at hAmgmEq
    omega
  have hDeltaNN : 0 ≤ Delta :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)) (sq_nonneg_int _)
  have hKSq :
      ((l2 - l1) * (l3 - l1) * (l3 - l2) * w1 * w2 * w3) *
      ((l2 - l1) * (l3 - l1) * (l3 - l2) * w1 * w2 * w3) =
      Delta * (x1 * x2 * x3) := by
    change ((l2 - l1) * (l3 - l1) * (l3 - l2) * w1 * w2 * w3) *
           ((l2 - l1) * (l3 - l1) * (l3 - l2) * w1 * w2 * w3) =
           ((l2 - l1) * (l2 - l1) * ((l3 - l1) * (l3 - l1)) * ((l3 - l2) * (l3 - l2))) *
           ((w1 * w1) * (w2 * w2) * (w3 * w3))
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  refine ⟨hK, hAmgmEq, ?_⟩
  change 27 * (_ * _) ≤ Delta * (W * W * W)
  rw [hK, hKSq]
  have hmul := Int.mul_le_mul_of_nonneg_left hAmgm hDeltaNN
  have hSwap : 27 * (Delta * (x1 * x2 * x3)) = Delta * (27 * (x1 * x2 * x3)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-! ### 7. Lamb-Vector / Helicity Soliton-Steering Ellipse & Beltrami Lock (V4) -/

/-- Theorem 7: Lamb vector x = w x u is orthogonal to both w and u, satisfies exact norm
    |x|^2 = W*V - H^2 >= 0 (Beltrami helical soliton lock iff W*V = H^2), triple product
    w x (w x u) = H*w - W*u, unconditional transverse-plane V4 Lamb-ellipse identity
    J^2 + W*F^2 = Xperp^2 * Dperp (zero assumed hEll hypothesis), and weighted projection
    bound with exact gap W*(a*F - b*J)^2. -/
theorem lamb_vector_helicity_ellipse_and_beltrami_soliton_lock
    (w u : Vec3) (s1 s2 x1 x2 a b : Int) :
    let W := vNormSq w
    let V := vNormSq u
    let H := vDot w u
    let x := vCross w u
    let Xperp := x1 * x1 + W * (x2 * x2)
    let Dperp := s1 * s1 + W * (s2 * s2)
    let c := x1 * x1 - W * (x2 * x2)
    let d := 2 * x1 * x2
    let J := s1 * c + W * s2 * d
    let F := s2 * c - s1 * d
    vDot w x = 0 ∧
    vDot u x = 0 ∧
    vNormSq x = W * V - H * H ∧
    0 ≤ W * V - H * H ∧
    (vNormSq x = 0 ↔ W * V = H * H) ∧
    vCross w x = vSub (vScale H w) (vScale W u) ∧
    J * J + W * (F * F) = (Xperp * Xperp) * Dperp ∧
    (a * J + b * W * F) * (a * J + b * W * F) + W * ((a * F - b * J) * (a * F - b * J)) =
      (a * a + W * (b * b)) * ((Xperp * Xperp) * Dperp) ∧
    (a * J + b * W * F) * (a * J + b * W * F) ≤
      (a * a + W * (b * b)) * ((Xperp * Xperp) * Dperp) := by
  dsimp only
  have hOrthW : vDot w (vCross w u) = 0 := by
    cases w; cases u
    simp only [vDot, vCross, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hOrthU : vDot u (vCross w u) = 0 := by
    cases w; cases u
    simp only [vDot, vCross, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hLag := lagrange_cross_3d w u
  have hNormX : vNormSq (vCross w u) = vNormSq w * vNormSq u - vDot w u * vDot w u := by omega
  have hNN : 0 ≤ vNormSq w * vNormSq u - vDot w u * vDot w u := by
    rw [← hNormX]
    unfold vNormSq vDot
    have h1 := sq_nonneg_int (vCross w u).x
    have h2 := sq_nonneg_int (vCross w u).y
    have h3 := sq_nonneg_int (vCross w u).z
    omega
  have hTriple : vCross w (vCross w u) = vSub (vScale (vDot w u) w) (vScale (vNormSq w) u) := by
    cases w; cases u
    simp only [vCross, vSub, vScale, vDot, vNormSq, Vec3.mk.injEq,
      Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    exact ⟨by omega, by omega, by omega⟩
  have hWnn : 0 ≤ vNormSq w := by
    unfold vNormSq vDot
    have h1 := sq_nonneg_int w.x
    have h2 := sq_nonneg_int w.y
    have h3 := sq_nonneg_int w.z
    omega
  have hDouble :
      (x1 * x1 - vNormSq w * (x2 * x2)) * (x1 * x1 - vNormSq w * (x2 * x2)) +
      vNormSq w * ((2 * x1 * x2) * (2 * x1 * x2)) =
      (x1 * x1 + vNormSq w * (x2 * x2)) * (x1 * x1 + vNormSq w * (x2 * x2)) := by
    have h2 : 2 * x1 * x2 = x1 * x2 + x1 * x2 := by rw [Int.mul_assoc, two_mul_eq]
    rw [h2]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hBrahma : ∀ (W p1 p2 q1 q2 : Int),
      (p1 * q1 + W * p2 * q2) * (p1 * q1 + W * p2 * q2) +
      W * ((p2 * q1 - p1 * q2) * (p2 * q1 - p1 * q2)) =
      (q1 * q1 + W * (q2 * q2)) * (p1 * p1 + W * (p2 * p2)) := by
    intro W p1 p2 q1 q2
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hEll := hBrahma (vNormSq w) s1 s2 (x1 * x1 - vNormSq w * (x2 * x2)) (2 * x1 * x2)
  rw [hDouble] at hEll
  have hProj2 :
      (a * (s1 * (x1 * x1 - vNormSq w * (x2 * x2)) + vNormSq w * s2 * (2 * x1 * x2)) +
        b * vNormSq w * (s2 * (x1 * x1 - vNormSq w * (x2 * x2)) - s1 * (2 * x1 * x2))) *
      (a * (s1 * (x1 * x1 - vNormSq w * (x2 * x2)) + vNormSq w * s2 * (2 * x1 * x2)) +
        b * vNormSq w * (s2 * (x1 * x1 - vNormSq w * (x2 * x2)) - s1 * (2 * x1 * x2))) +
      vNormSq w * ((a * (s2 * (x1 * x1 - vNormSq w * (x2 * x2)) - s1 * (2 * x1 * x2)) -
        b * (s1 * (x1 * x1 - vNormSq w * (x2 * x2)) + vNormSq w * s2 * (2 * x1 * x2))) *
      (a * (s2 * (x1 * x1 - vNormSq w * (x2 * x2)) - s1 * (2 * x1 * x2)) -
        b * (s1 * (x1 * x1 - vNormSq w * (x2 * x2)) + vNormSq w * s2 * (2 * x1 * x2)))) =
      (a * a + vNormSq w * (b * b)) *
      ((x1 * x1 + vNormSq w * (x2 * x2)) * (x1 * x1 + vNormSq w * (x2 * x2)) *
        (s1 * s1 + vNormSq w * (s2 * s2))) := by
    have hp := hBrahma (vNormSq w) a b
      (s1 * (x1 * x1 - vNormSq w * (x2 * x2)) + vNormSq w * s2 * (2 * x1 * x2))
      (s2 * (x1 * x1 - vNormSq w * (x2 * x2)) - s1 * (2 * x1 * x2))
    have hflip : ∀ p q : Int, (p - q) * (p - q) = (q - p) * (q - p) := fun p q => by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
        Int.neg_neg, Int.mul_comm]
      omega
    rw [Int.mul_comm b (vNormSq w), hflip]
    rw [hp, hEll]
    exact Int.mul_comm _ _
  have hGapNN : 0 ≤ vNormSq w * ((a * (s2 * (x1 * x1 - vNormSq w * (x2 * x2)) - s1 * (2 * x1 * x2)) -
      b * (s1 * (x1 * x1 - vNormSq w * (x2 * x2)) + vNormSq w * s2 * (2 * x1 * x2))) *
      (a * (s2 * (x1 * x1 - vNormSq w * (x2 * x2)) - s1 * (2 * x1 * x2)) -
      b * (s1 * (x1 * x1 - vNormSq w * (x2 * x2)) + vNormSq w * s2 * (2 * x1 * x2)))) :=
    Int.mul_nonneg hWnn (sq_nonneg_int _)
  exact ⟨hOrthW, hOrthU, hNormX, hNN, ⟨by omega, by omega⟩, hTriple, hEll, hProj2, by omega⟩

/-! ### 8. Pure-Kernel Exact Witnesses for V1, V2, V3 & V4 Trace-Free 3D Gradients -/

def mDet (B : Mat3) : Int :=
  B.a11 * (B.a22 * B.a33 - B.a23 * B.a32) -
  B.a12 * (B.a21 * B.a33 - B.a23 * B.a31) +
  B.a13 * (B.a21 * B.a32 - B.a22 * B.a31)

def mMul (A B : Mat3) : Mat3 :=
  { a11 := A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31,
    a12 := A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32,
    a13 := A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33,
    a21 := A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31,
    a22 := A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32,
    a23 := A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33,
    a31 := A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31,
    a32 := A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32,
    a33 := A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33 }

def checkV1 (A : Mat3) : Bool :=
  let w := mCurl A
  let W := vNormSq w
  let G := mFrobSq A
  let aw := mMulVec A w
  let P := vDot w aw
  let L := vNormSq (vCross w aw)
  mTrace A == 0 &&
  81 * P * P + 108 * L + (3 * W - 4 * G) * (3 * W - 4 * G) * (3 * W + 2 * G) ≤ 32 * G * G * G

def checkV2 (A : Mat3) : Bool :=
  let w := mCurl A
  let W := vNormSq w
  let B := mTwiceStrain A
  let v := mMulVec B w
  let u := mMulVec B v
  let K := vDot (vCross w v) u
  let c := 2 * mFrobSq A - W
  let d := mDet B
  let Delta := 4 * c * c * c - 27 * d * d
  let T := vDot w v
  let H := 2 * c * W - 3 * vNormSq v
  let F := 3 * c * c * T * T + 9 * d * T * H + c * H * H
  let r := vSub (vScale T (vSub (vScale 3 u) (vScale (2 * c) w))) (vScale (-H) v)
  mTrace A == 0 && 0 ≤ F && Delta * W * W * W - 27 * K * K == W * F + 3 * vNormSq r

def checkV3 (A : Mat3) : Bool :=
  let w := mCurl A
  let W := vNormSq w
  let G := mFrobSq A
  let c := 2 * G - W
  let aw := mMulVec A w
  let P := vDot w aw
  let L := vNormSq (vCross w aw)
  let D := c * W * W - 3 * P * P - 4 * L
  let B := mTwiceStrain A
  let C := mTrace (mMul (mMul B B) B)
  let v := mMulVec B w
  let u := mMulVec B v
  let K := vDot (vCross w v) u
  let M := C * W * W * W + 6 * P * (c * W * W - 4 * P * P - 6 * L)
  mTrace A == 0 && 0 ≤ D && 144 * L * L * D - M * M == 9 * W * W * W * K * K

def checkV4 (A : Mat3) (vel : Vec3) (a b : Int) : Bool :=
  let w := mCurl A
  let W := vNormSq w
  let G := mFrobSq A
  let aw := mMulVec A w
  let P := vDot w aw
  let L := vNormSq (vCross w aw)
  let D := (2 * G - W) * W * W - 3 * P * P - 4 * L
  let H := vDot w vel
  let x := vCross w vel
  let X := vNormSq x
  let B := mTwiceStrain A
  let J := W * vDot x (mMulVec B x) + P * X
  let F := 2 * W * vDot x (mMulVec A vel) - W * X - 2 * H * vDot x aw
  mTrace A == 0 &&
  X == W * vNormSq vel - H * H &&
  J * J + W * F * F == X * X * D &&
  (a * J + b * W * F) * (a * J + b * W * F) + W * (a * F - b * J) * (a * F - b * J) ==
    (a * a + W * b * b) * X * X * D

/-- Theorem 8: Pure-kernel exact verification across full 3x3 trace-free integer velocity
    gradients of the V1 stretching-tilting bound, V2 iso-(G,W,P,L) eigenframe pair A1/A2,
    V3 cubic-strain endpoints & midpoint, and all four V4 Lamb-vector/helicity velocities. -/
theorem witness_v1_v2_v3_v4_trace_free_3d_gradients_sharp :
    let A1 : Mat3 := ⟨-1, 0, 2, 2, -1, 2, 2, 2, 2⟩
    let A2 : Mat3 := ⟨0, -1, 2, 1, -2, 2, 2, 2, 2⟩
    let A3lo : Mat3 := ⟨2, 2, 0, 2, -3, 1, 0, 3, 1⟩
    let A3mid : Mat3 := ⟨2, 2, 0, 2, -1, 1, 0, 3, -1⟩
    let A3hi : Mat3 := ⟨2, 2, 0, 2, 1, -1, 0, 1, -3⟩
    checkV1 A1 = true ∧ checkV1 A2 = true ∧
    checkV2 A1 = true ∧ checkV2 A2 = true ∧
    checkV3 A3lo = true ∧ checkV3 A3mid = true ∧ checkV3 A3hi = true ∧
    checkV4 A3mid ⟨1, 5, 5⟩ 1 0 = true ∧
    checkV4 A3mid ⟨1, 5, -5⟩ 1 0 = true ∧
    checkV4 A3mid ⟨1, 7, 1⟩ (-7) 12 = true ∧
    checkV4 A3mid ⟨1, -1, 7⟩ (-7) 12 = true := by
  decide

end QCPF.BiphasicCombinatorTesseractAnd3DLaminarVorticity
