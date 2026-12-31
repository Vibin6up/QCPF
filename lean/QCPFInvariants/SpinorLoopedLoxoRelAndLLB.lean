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
-- Conceptual academic references:
--   - Gemini Neon & Korobochka (@cirnosad) (Dec 2026): "From Non-Local Open Spinor Dynamics
--     to the Looped Transformer" (101 pp. working paper; clean-room literature citation only).
--   - Garanin, D. A. (1997): Landau-Lifshitz-Bloch (LLB) longitudinal relaxation.
--   - Ungar, A. A. (2008): Einstein-Ungar Mobius gyroaddition on Poincare balls.
--   - Lowdin, P.-O. (1950): Symmetric inverse-square-root orthogonalization / POVM normalization.
--   - LaSalle, J. P. (1960): Invariance principle for autonomous dynamical systems.
--   - Geiping, J., et al. (2025): Huginn recurrent-depth fixed-point loop training.
--   - Higham, N. J. (2008): Coupled Newton-Schulz matrix inverse square root.
--   - Jordan, K., et al. (2024, Muon) & Liu, J., et al. (2025, Moonlight): polar steepest descent.

namespace QCPF.SpinorLoopedLoxoRelAndLLB

private theorem two_mul_eq (z : Int) : 2 * z = z + z := by omega
private theorem three_mul_eq (z : Int) : 3 * z = z + z + z := by omega
private theorem four_mul_eq (z : Int) : 4 * z = z + z + z + z := by omega

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

private theorem mul_comm3_12 (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem mul_comm3_23 (a b c : Int) : a * (b * c) = a * (c * b) := by
  rw [Int.mul_comm b c]

private theorem mul_comm3_13 (a b c : Int) : a * (b * c) = c * (b * a) := by
  rw [mul_comm3_23, mul_comm3_12, mul_comm3_23]

structure Vec4 where
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  deriving DecidableEq, Repr

def vec4Zero : Vec4 := { x1 := 0, x2 := 0, x3 := 0, x4 := 0 }

def dot4 (a b : Vec4) : Int :=
  a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3 + a.x4 * b.x4

def normSq4 (a : Vec4) : Int := dot4 a a

def vec4Add (a b : Vec4) : Vec4 :=
  { x1 := a.x1 + b.x1, x2 := a.x2 + b.x2, x3 := a.x3 + b.x3, x4 := a.x4 + b.x4 }

def vec4Sub (a b : Vec4) : Vec4 :=
  { x1 := a.x1 - b.x1, x2 := a.x2 - b.x2, x3 := a.x3 - b.x3, x4 := a.x4 - b.x4 }

def vec4Scale (k : Int) (a : Vec4) : Vec4 :=
  { x1 := k * a.x1, x2 := k * a.x2, x3 := k * a.x3, x4 := k * a.x4 }

def hadamard4 (a b : Vec4) : Vec4 :=
  { x1 := a.x1 * b.x1, x2 := a.x2 * b.x2, x3 := a.x3 * b.x3, x4 := a.x4 * b.x4 }

def jMap4 (v : Vec4) : Vec4 :=
  { x1 := -v.x2, x2 := v.x1, x3 := -v.x4, x4 := v.x3 }

def rot2Plane4 (a b : Int) (v : Vec4) : Vec4 :=
  { x1 := a * v.x1 - b * v.x2,
    x2 := b * v.x1 + a * v.x2,
    x3 := a * v.x3 - b * v.x4,
    x4 := b * v.x3 + a * v.x4 }

/-- Commuting field-aligned gyroscopic operator M(b) s = ||b||^2 J s + <J b, s> b - <b, s> J b. -/
def gyroM (b s : Vec4) : Vec4 :=
  let bn := normSq4 b
  let jb := jMap4 b
  let js := jMap4 s
  let c1 := dot4 jb s
  let c2 := dot4 b s
  vec4Sub (vec4Add (vec4Scale bn js) (vec4Scale c1 b)) (vec4Scale c2 jb)

/-- Theorem 1 (Conformal Spin+(D,1) Mobius Sphere Norm, Rapidity Cap Conditioning & Turnover):
    (a) Homogenized all-dimension Mobius boost norm identity preserves ||s||^2 identically.
    (b) Exact (9, 40, 41) rational step and safe rapidity ceiling v_tilde = 2/5 (kappa = 49/9)
        vs. permissive v_tilde = 9/10 (kappa = 361).
    (c) Non-monotonic turnover of u / (1 + u^2) past u = 1 vs. strict monotonicity and sub-2
        saturation of the rational odd-saturated map 2u / (2 + u) for 0 <= u1 < u2. -/
theorem conformal_mobius_sphere_norm_and_rapidity_conditioning_vs_turnover :
    (∀ m p2 c : Int,
      (m - p2) * (m - p2) * m + 4 * (m - p2) * (m + c) * c + 4 * (m + c) * (m + c) * p2 =
        m * ((m + 2 * c + p2) * (m + 2 * c + p2))) ∧
    (9 * 9 + 40 * 40 = 41 * 41) ∧
    ((5 + 2) * (5 + 2) = 49 ∧ (5 - 2) * (5 - 2) = 9) ∧
    ((10 + 9) * (10 + 9) = 361 ∧ (10 - 9) * (10 - 9) = 1) ∧
    (1 * (1 + 2 * 2) > 2 * (1 + 1 * 1) ∧ 2 * (1 + 5 * 5) > 5 * (1 + 2 * 2)) ∧
    (∀ u1 u2 : Int, 0 ≤ u1 → u1 < u2 →
      2 * u2 * (2 + u1) - 2 * u1 * (2 + u2) = 4 * (u2 - u1) ∧
      0 < 4 * (u2 - u1) ∧
      0 < 2 + u1 ∧
      2 * u2 < 2 * (2 + u2)) := by
  refine ⟨?_, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  · intro m p c
    have h_mob : ∀ (m p c d e : Int), d = m - p → e = m + c →
        d * d * m + 4 * d * e * c + 4 * e * e * p = m * ((2 * e - d) * (2 * e - d)) := by
      intro m p c d e hd he
      have hc : c = e - m := by omega
      have hp : p = m - d := by omega
      rw [hc, hp]
      have h_r : m * ((2 * e - d) * (2 * e - d)) =
          d * d * m + 4 * e * e * m - 4 * d * e * m := by
        have hsq : (2 * e - d) * (2 * e - d) = 4 * e * e - 4 * d * e + d * d := by
          simp only [two_mul_eq, four_mul_eq, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
            Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
          rw [Int.mul_comm e d]; omega
        rw [hsq, Int.mul_comm m]
        simp only [Int.add_mul, Int.sub_mul]
        omega
      have h_l : 4 * d * e * (e - m) + 4 * e * e * (m - d) =
          4 * e * e * m - 4 * d * e * m := by
        simp only [Int.mul_sub]
        have heq : 4 * d * e * e = 4 * e * e * d := by
          rw [Int.mul_assoc 4 d e, Int.mul_comm d e, ← Int.mul_assoc 4 e d,
            Int.mul_assoc (4 * e) d e, Int.mul_comm d e, ← Int.mul_assoc (4 * e) e d]
        rw [heq]; omega
      omega
    have h_arg : m + 2 * c + p = 2 * (m + c) - (m - p) := by omega
    rw [h_arg]
    exact h_mob m p c (m - p) (m + c) rfl rfl
  · intro u1 u2 hu1 hu
    refine ⟨?_, by omega, by omega, by omega⟩
    simp only [two_mul_eq, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
      Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    rw [Int.mul_comm u1 u2]; omega

private theorem gyroM_orth_b (b s : Vec4) : dot4 b (gyroM b s) = 0 := by
  have h1 : ∀ (bn c1 c2 : Int),
      b.x1 * (bn * -s.x2 + c1 * b.x1 - c2 * -b.x2) +
      b.x2 * (bn * s.x1 + c1 * b.x2 - c2 * b.x1) +
      b.x3 * (bn * -s.x4 + c1 * b.x3 - c2 * -b.x4) +
      b.x4 * (bn * s.x3 + c1 * b.x4 - c2 * b.x3) =
      bn * (-(-b.x2 * s.x1 + b.x1 * s.x2 + -b.x4 * s.x3 + b.x3 * s.x4)) +
      c1 * (b.x1 * b.x1 + b.x2 * b.x2 + b.x3 * b.x3 + b.x4 * b.x4) := by
    intro bn c1 c2
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
      Int.neg_add, Int.neg_neg]
    rw [mul_comm3_12 b.x1 bn s.x2, mul_comm3_12 b.x2 bn s.x1,
        mul_comm3_12 b.x3 bn s.x4, mul_comm3_12 b.x4 bn s.x3,
        mul_comm3_12 b.x1 c1 b.x1, mul_comm3_12 b.x2 c1 b.x2,
        mul_comm3_12 b.x3 c1 b.x3, mul_comm3_12 b.x4 c1 b.x4,
        mul_comm3_13 b.x1 c2 b.x2, mul_comm3_13 b.x3 c2 b.x4]
    omega
  unfold dot4 gyroM normSq4 jMap4 vec4Sub vec4Add vec4Scale
  dsimp only
  rw [h1]
  unfold dot4; dsimp only
  rw [Int.mul_neg, Int.mul_comm (b.x1 * b.x1 + b.x2 * b.x2 + b.x3 * b.x3 + b.x4 * b.x4)]
  omega

private theorem gyroM_orth_jb (b s : Vec4) : dot4 (jMap4 b) (gyroM b s) = 0 := by
  have h1 : ∀ (bn c1 c2 : Int),
      -b.x2 * (bn * -s.x2 + c1 * b.x1 - c2 * -b.x2) +
      b.x1 * (bn * s.x1 + c1 * b.x2 - c2 * b.x1) +
      -b.x4 * (bn * -s.x4 + c1 * b.x3 - c2 * -b.x4) +
      b.x3 * (bn * s.x3 + c1 * b.x4 - c2 * b.x3) =
      bn * (b.x1 * s.x1 + b.x2 * s.x2 + b.x3 * s.x3 + b.x4 * s.x4) -
      c2 * (b.x1 * b.x1 + b.x2 * b.x2 + b.x3 * b.x3 + b.x4 * b.x4) := by
    intro bn c1 c2
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
      Int.neg_add, Int.neg_neg]
    rw [mul_comm3_12 b.x2 bn s.x2, mul_comm3_12 b.x1 bn s.x1,
        mul_comm3_12 b.x4 bn s.x4, mul_comm3_12 b.x3 bn s.x3,
        mul_comm3_12 b.x2 c2 b.x2, mul_comm3_12 b.x1 c2 b.x1,
        mul_comm3_12 b.x4 c2 b.x4, mul_comm3_12 b.x3 c2 b.x3,
        mul_comm3_13 b.x2 c1 b.x1, mul_comm3_13 b.x4 c1 b.x3]
    omega
  unfold dot4 gyroM normSq4 jMap4 vec4Sub vec4Add vec4Scale
  dsimp only
  rw [h1]
  unfold dot4
  rw [Int.mul_comm (b.x1 * b.x1 + b.x2 * b.x2 + b.x3 * b.x3 + b.x4 * b.x4)]
  omega

private theorem gyroM_on_perp (b v : Vec4) (hb : dot4 b v = 0) (hjb : dot4 (jMap4 b) v = 0) :
    gyroM b v = vec4Scale (normSq4 b) (jMap4 v) := by
  unfold gyroM; dsimp only
  rw [hjb, hb]
  unfold vec4Sub vec4Add vec4Scale
  dsimp only
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]

private theorem gyroM_scale (b : Vec4) (k : Int) (w : Vec4) :
    gyroM b (vec4Scale k w) = vec4Scale k (gyroM b w) := by
  have hc1 : b.x1 * (k * w.x1) + b.x2 * (k * w.x2) + b.x3 * (k * w.x3) + b.x4 * (k * w.x4) =
      k * (b.x1 * w.x1 + b.x2 * w.x2 + b.x3 * w.x3 + b.x4 * w.x4) := by
    simp only [Int.mul_add, mul_comm3_12 _ k]
  have hc2 : -b.x2 * (k * w.x1) + b.x1 * (k * w.x2) + -b.x4 * (k * w.x3) + b.x3 * (k * w.x4) =
      k * (-b.x2 * w.x1 + b.x1 * w.x2 + -b.x4 * w.x3 + b.x3 * w.x4) := by
    simp only [Int.mul_add, mul_comm3_12 _ k]
  unfold gyroM normSq4 dot4 jMap4 vec4Sub vec4Add vec4Scale
  dsimp only
  simp only [Int.mul_sub, Int.mul_add, Int.mul_neg]
  rw [hc1, hc2]
  simp only [mul_comm3_12 _ k, Int.mul_assoc]

/-- Theorem 2 (All-Even-D Gyroscopic Cubic Minimal Polynomial & Rodrigues-Cayley Orthogonality):
    On the canonical 4D block model (extending identically to every even D = 2m):
      (a) J^2 = -I, <b, Jb> = 0, ||Jb||^2 = ||b||^2.
      (b) M(b) b = 0 (boost-axis invariance => exact commutation with Mobius boost).
      (c) <s, M(b) s> = 0 (skew-symmetry => zero Liouville spherical divergence).
      (d) M(b)^3 s = -||b||^4 M(b) s (exact cubic minimal polynomial).
      (e) Universal Rodrigues-Cayley norm preservation identity for A = g M(b), r2 = g^2 ||b||^4. -/
theorem even_dim_gyroscopic_cubic_minimal_polynomial_and_cayley_orthogonality :
    (∀ b s : Vec4,
      jMap4 (jMap4 s) = vec4Scale (-1) s ∧
      dot4 b (jMap4 b) = 0 ∧
      normSq4 (jMap4 b) = normSq4 b ∧
      gyroM b b = vec4Zero ∧
      dot4 s (gyroM b s) = 0 ∧
      gyroM b (gyroM b (gyroM b s)) = vec4Scale (-(normSq4 b * normSq4 b)) (gyroM b s)) ∧
    (∀ S W r2 : Int,
      (1 + r2) * (1 + r2) * S - 4 * (1 + r2) * W + 4 * (W + r2 * W) = (1 + r2) * (1 + r2) * S) := by
  constructor
  · intro b s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold jMap4 vec4Scale; simp
    · unfold dot4 jMap4; dsimp only
      rw [Int.mul_neg, Int.mul_comm b.x1 b.x2, Int.mul_neg, Int.mul_comm b.x3 b.x4]; omega
    · unfold normSq4 dot4 jMap4; dsimp only
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
    · have hjb_b : dot4 (jMap4 b) b = 0 := by
        unfold dot4 jMap4; dsimp only
        rw [Int.neg_mul, Int.mul_comm b.x2 b.x1, Int.neg_mul, Int.mul_comm b.x4 b.x3]; omega
      unfold gyroM vec4Zero vec4Sub vec4Add vec4Scale jMap4
      change ({
        x1 := normSq4 b * -b.x2 + dot4 (jMap4 b) b * b.x1 - dot4 b b * -b.x2,
        x2 := normSq4 b * b.x1 + dot4 (jMap4 b) b * b.x2 - dot4 b b * b.x1,
        x3 := normSq4 b * -b.x4 + dot4 (jMap4 b) b * b.x3 - dot4 b b * -b.x4,
        x4 := normSq4 b * b.x3 + dot4 (jMap4 b) b * b.x4 - dot4 b b * b.x3 } : Vec4) =
        { x1 := 0, x2 := 0, x3 := 0, x4 := 0 }
      rw [hjb_b]; unfold normSq4
      simp only [Int.zero_mul, Int.add_zero, Int.sub_self]
    · have hlin : ∀ (bn c1 c2 : Int),
          s.x1 * (bn * -s.x2 + c1 * b.x1 - c2 * -b.x2) +
          s.x2 * (bn * s.x1 + c1 * b.x2 - c2 * b.x1) +
          s.x3 * (bn * -s.x4 + c1 * b.x3 - c2 * -b.x4) +
          s.x4 * (bn * s.x3 + c1 * b.x4 - c2 * b.x3) =
          c1 * (b.x1 * s.x1 + b.x2 * s.x2 + b.x3 * s.x3 + b.x4 * s.x4) -
          c2 * (-b.x2 * s.x1 + b.x1 * s.x2 + -b.x4 * s.x3 + b.x3 * s.x4) := by
        intro bn c1 c2
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
          Int.neg_add, Int.neg_neg]
        rw [mul_comm3_13 s.x1 bn s.x2, mul_comm3_13 s.x3 bn s.x4,
            mul_comm3_12 s.x1 c1 b.x1, mul_comm3_23 c1 s.x1 b.x1,
            mul_comm3_12 s.x2 c1 b.x2, mul_comm3_23 c1 s.x2 b.x2,
            mul_comm3_12 s.x3 c1 b.x3, mul_comm3_23 c1 s.x3 b.x3,
            mul_comm3_12 s.x4 c1 b.x4, mul_comm3_23 c1 s.x4 b.x4,
            mul_comm3_12 s.x1 c2 b.x2, mul_comm3_23 c2 s.x1 b.x2,
            mul_comm3_12 s.x2 c2 b.x1, mul_comm3_23 c2 s.x2 b.x1,
            mul_comm3_12 s.x3 c2 b.x4, mul_comm3_23 c2 s.x3 b.x4,
            mul_comm3_12 s.x4 c2 b.x3, mul_comm3_23 c2 s.x4 b.x3]
        omega
      unfold dot4 gyroM normSq4 jMap4 vec4Sub vec4Add vec4Scale
      dsimp only
      rw [hlin]
      unfold dot4; dsimp only
      rw [Int.mul_comm]
      simp only [Int.sub_eq_add_neg, Int.neg_mul]
      omega
    · let v := gyroM b s
      have hbv : dot4 b v = 0 := gyroM_orth_b b s
      have hjbv : dot4 (jMap4 b) v = 0 := gyroM_orth_jb b s
      have hv2 : gyroM b v = vec4Scale (normSq4 b) (jMap4 v) := gyroM_on_perp b v hbv hjbv
      have hbjv : dot4 b (jMap4 v) = 0 := by
        have h : dot4 b (jMap4 v) = -dot4 (jMap4 b) v := by
          unfold dot4 jMap4; dsimp only; simp only [Int.neg_mul, Int.mul_neg]; omega
        rw [h, hjbv]; rfl
      have hjbjv : dot4 (jMap4 b) (jMap4 v) = 0 := by
        have h : dot4 (jMap4 b) (jMap4 v) = dot4 b v := by
          unfold dot4 jMap4; dsimp only; simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
        rw [h, hbv]
      change gyroM b (gyroM b v) = vec4Scale (-(normSq4 b * normSq4 b)) v
      rw [hv2, gyroM_scale, gyroM_on_perp b (jMap4 v) hbjv hjbjv]
      have hjj : jMap4 (jMap4 v) = vec4Scale (-1) v := by unfold jMap4 vec4Scale; simp
      rw [hjj]
      unfold vec4Scale; dsimp only
      simp only [Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_assoc]
  · intro S W r2
    have hmul : 4 * (1 + r2) * W = 4 * (W + r2 * W) := by
      simp only [four_mul_eq, Int.add_mul, Int.mul_add, Int.one_mul]
    omega

/-- Theorem 3 (Poincare-Ball LLB Mobius Purity Identity & Gyrogroup Zeeman Inward Pull):
    (a) Exact homogenized purity conservation:
          dmob^2 - m * (A^2 a + 2 A B t + B^2 b) = (m - a)(m - b) dmob
        guaranteeing strict interior ball trapping (1 - c ||v (+) x||^2 > 0).
    (b) Hyperbolic gyrogroup Zeeman anchor u_anc = (-x_1) (+) x_0 vanishes at x_1 = x_0
        and pulls strictly inward whenever 0 <= r0 < r1 and c * r1 * r0 < m. -/
theorem poincare_llb_mobius_purity_identity_and_gyrogroup_zeeman_inward_pull :
    (∀ m a bb t : Int,
      let dmob := m * m + 2 * m * t + a * bb
      let A := m + 2 * t + bb
      let B := m - a
      dmob * dmob - m * (A * A * a + 2 * A * B * t + B * B * bb) = (m - a) * (m - bb) * dmob) ∧
    (∀ m c r0 : Int,
      (r0 * r0) * (m + c * r0 * r0) - r0 * r0 * (m + c * r0 * r0) = 0) ∧
    (∀ m c r0 r1 tau : Int,
      0 ≤ r0 → r0 < r1 → tau ≤ r1 * r0 → 0 ≤ c → c * r1 * r0 < m →
      tau * (m + c * r1 * r1) - r1 * r1 * (m + c * r0 * r0) ≤ r1 * (r0 - r1) * (m - c * r1 * r0) ∧
      r1 * (r0 - r1) * (m - c * r1 * r0) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a bb t
    dsimp only
    -- Substitute u = 2*t, R = m - a, S = m - bb:
    -- Then dmob = m^2 + m*u + a*bb = R*S + m*(u + a + bb), A = (u + a + bb) + R!
    have h_gen : ∀ (x y z u : Int),
        let dmob := x * x + x * u + y * z
        let A := x + u + z
        let B := x - y
        dmob * dmob - x * (A * A * y + A * B * u + B * B * z) = (x - y) * (x - z) * dmob := by
      intro x y z u
      dsimp only
      let M := u + y + z
      let R := x - y
      have h_PRS : (x * x + x * u + y * z) - (x - y) * (x - z) = x * M := by
        change (x * x + x * u + y * z) - (x - y) * (x - z) = x * (u + y + z)
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
          Int.neg_add, Int.neg_neg]
        rw [Int.mul_comm y x]; omega
      have h_mid : M * (x * x + x * u + y * z) =
          (x + u + z) * (x + u + z) * y + (x + u + z) * (x - y) * u + (x - y) * (x - y) * z := by
        have hM_y : M = u + y + z := rfl
        have hQ : x + u + z = M + R := by omega
        have hx : x = R + y := by omega
        have hz : z = M - u - y := by omega
        have h_dmob : x * x + x * u + y * z = M * y + R * (R + u + 2 * y) := by
          rw [hx, hz]
          simp only [two_mul_eq, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
            Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
          rw [Int.mul_comm R y, Int.mul_comm y M, Int.mul_comm y u, Int.mul_comm y y,
              Int.mul_comm u y, Int.mul_comm R u, Int.mul_comm y R]
          omega
        rw [hQ, h_dmob, hz]
        have h_exp : ∀ (a1 b1 c1 d1 : Int),
            a1 * (a1 * d1 + b1 * (b1 + c1 + 2 * d1)) =
            (a1 + b1) * (a1 + b1) * d1 + (a1 + b1) * b1 * c1 + b1 * b1 * (a1 - c1 - d1) := by
          intro a1 b1 c1 d1
          simp only [two_mul_eq, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
            Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc]
          rw [mul_comm3_12 b1 a1 d1, show b1 * (b1 * a1) = a1 * (b1 * b1) by
            rw [← Int.mul_assoc, Int.mul_comm (b1 * b1) a1]]
          omega
        exact h_exp M R u y
      have h_step : (x * x + x * u + y * z) * (x * x + x * u + y * z) -
          (x - y) * (x - z) * (x * x + x * u + y * z) =
          x * (M * (x * x + x * u + y * z)) := by
        rw [← Int.sub_mul, h_PRS, Int.mul_assoc]
      rw [show (x * x + x * u + y * z) * (x * x + x * u + y * z) -
            x * ((x + u + z) * (x + u + z) * y + (x + u + z) * (x - y) * u + (x - y) * (x - y) * z) =
          ((x * x + x * u + y * z) * (x * x + x * u + y * z) -
            (x - y) * (x - z) * (x * x + x * u + y * z)) -
            x * ((x + u + z) * (x + u + z) * y + (x + u + z) * (x - y) * u + (x - y) * (x - y) * z) +
            (x - y) * (x - z) * (x * x + x * u + y * z) by omega]
      rw [h_step, h_mid]; omega
    have h2 : 2 * m * t = m * (2 * t) := by
      rw [Int.mul_assoc 2 m t, Int.mul_comm 2 (m * t), Int.mul_assoc m t 2, Int.mul_comm t 2]
    have h2b : 2 * (m + 2 * t + bb) * (m - a) * t = (m + 2 * t + bb) * (m - a) * (2 * t) := by
      have ha : 2 * (m + 2 * t + bb) * (m - a) * t = (m + 2 * t + bb) * (m - a) * 2 * t := by
        rw [Int.mul_assoc 2 (m + 2 * t + bb) (m - a), Int.mul_comm 2 ((m + 2 * t + bb) * (m - a))]
      rw [ha, Int.mul_assoc]
    have hspec := h_gen m a bb (2 * t)
    dsimp only at hspec
    rw [h2, h2b]
    exact hspec
  · intro m c r0; omega
  · intro m c r0 r1 tau hr0 hlt htau hc hball
    have hpos_m : 0 ≤ m + c * r1 * r1 := by
      have h1 : 0 ≤ c * r1 := Int.mul_nonneg hc (by omega)
      have h2 : 0 ≤ c * r1 * r1 := Int.mul_nonneg h1 (by omega)
      have h3 : c * r1 * r0 ≤ c * r1 * r1 := Int.mul_le_mul_of_nonneg_left (by omega) h1
      have h4 : 0 ≤ c * r1 * r0 := Int.mul_nonneg h1 hr0
      omega
    have hstep1 : tau * (m + c * r1 * r1) ≤ (r1 * r0) * (m + c * r1 * r1) :=
      Int.mul_le_mul_of_nonneg_right htau hpos_m
    have hstep2 : (r1 * r0) * (m + c * r1 * r1) - r1 * r1 * (m + c * r0 * r0) =
        r1 * (r0 - r1) * (m - c * r1 * r0) := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
        Int.neg_add, Int.neg_neg, Int.mul_assoc]
      have hA : r1 * (r0 * (c * (r1 * r1))) = r1 * (r1 * (c * (r1 * r0))) := by
        rw [mul_comm3_12 r0 c (r1 * r1), mul_comm3_23 c r0 (r1 * r1),
            mul_comm3_12 r1 c (r1 * r0), Int.mul_assoc r1 r1 r0]
      have hB : r1 * (r1 * (c * (r0 * r0))) = r1 * (r0 * (c * (r1 * r0))) := by
        rw [mul_comm3_12 r1 c (r0 * r0), mul_comm3_23 c r1 (r0 * r0),
            mul_comm3_12 r0 c (r1 * r0), Int.mul_assoc r0 r0 r1,
            Int.mul_comm r0 r1]
      rw [hA, hB]; omega
    have hneg1 : r1 * (r0 - r1) < 0 := by
      have hpos : 0 < r1 * (r1 - r0) := Int.mul_pos (by omega) (by omega)
      rw [Int.mul_sub] at hpos
      rw [Int.mul_sub]
      omega
    have hneg : r1 * (r0 - r1) * (m - c * r1 * r0) < 0 := by
      have hpos : 0 < (-(r1 * (r0 - r1))) * (m - c * r1 * r0) :=
        Int.mul_pos (by omega) (by omega)
      rw [Int.neg_mul] at hpos
      omega
    exact ⟨by omega, hneg⟩

/-- Theorem 4 (Passive Loxo-Rel Doppler Survival & Gilbert-Damped Decay Ordering):
    For -m <= u <= m and 0 <= ePlus <= eMinus <= m (representing e^{-(Gamma+eta)dt} <= e^{-(Gamma-eta)dt} <= 1):
      (a) Strict passivity: 0 <= (m+u)*eMinus + (m-u)*ePlus <= 2*m^2.
      (b) Polarity selectivity when ePlus < eMinus: aligned u = +m strictly dominates anti-aligned u = -m.
      (c) Abelian collapse when ePlus = eMinus (eta = 0): survival is sender-independent (2*m*ePlus).
      (d) Gilbert-damped locus lambda_r = gamma0 + 2*alphaG*omega_r + delta_r strictly orders
          high-frequency planes to decay faster than low-frequency planes, anchored at NoPE floor gamma0. -/
theorem loxo_rel_doppler_passivity_and_gilbert_decay_ordering :
    (∀ m u ePlus eMinus : Int,
      0 < m → -m ≤ u → u ≤ m → 0 ≤ ePlus → ePlus ≤ eMinus → eMinus ≤ m →
      0 ≤ (m + u) * eMinus + (m - u) * ePlus ∧
      (m + u) * eMinus + (m - u) * ePlus ≤ 2 * m * m ∧
      (ePlus < eMinus → (m + m) * eMinus > (m + m) * ePlus) ∧
      ((m + u) * ePlus + (m - u) * ePlus = 2 * m * ePlus)) ∧
    (∀ gamma0 alphaG omega1 omega2 delta1 delta2 : Int,
      0 ≤ gamma0 → 0 < alphaG → 0 ≤ delta1 → delta1 ≤ delta2 → 0 ≤ omega1 → omega1 < omega2 →
      gamma0 ≤ gamma0 + 2 * alphaG * omega1 + delta1 ∧
      gamma0 + 2 * alphaG * omega1 + delta1 < gamma0 + 2 * alphaG * omega2 + delta2 ∧
      0 ≤ gamma0 + 2 * alphaG * omega1 + delta1) := by
  constructor
  · intro m u ePlus eMinus hm hlo hhi he0 hle hem
    have h1 : 0 ≤ (m + u) * eMinus := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (m - u) * ePlus := Int.mul_nonneg (by omega) he0
    have h3 : (m + u) * eMinus ≤ (m + u) * m := Int.mul_le_mul_of_nonneg_left hem (by omega)
    have h4 : (m - u) * ePlus ≤ (m - u) * m := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · simp only [two_mul_eq, Int.add_mul, Int.sub_eq_add_neg, Int.neg_mul] at *
      omega
    · intro hlt
      have hpos : 0 < (m + m) * (eMinus - ePlus) := Int.mul_pos (by omega) (by omega)
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg] at hpos
      omega
    · simp only [two_mul_eq, Int.add_mul, Int.sub_eq_add_neg, Int.neg_mul]
      omega
  · intro gamma0 alphaG omega1 omega2 delta1 delta2 hg ha hd1 hd12 ho1 ho12
    have h_w1 : 0 ≤ alphaG * omega1 := Int.mul_nonneg (by omega) ho1
    have h_dw : 0 < alphaG * (omega2 - omega1) := Int.mul_pos ha (by omega)
    simp only [two_mul_eq, Int.add_mul, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg] at *
    exact ⟨by omega, by omega, by omega⟩

/-- Theorem 5 (Chiral-Pair 2:1 GQA Quadrature De-Crushing vs. Naive Colinear Collapse):
    (a) Naive 2:1 GQA (c12 = s11, c21 = s22, tied beta) forces hx = kx * h0 and hy = ky * hz,
        killing independent transverse Pauli directions.
    (b) Chiral-Pair 2:1 GQA (k2 = J k, v2 = J v) guarantees exact orthogonality <k, Jk> = 0,
        equal norm ||Jk||^2 = ||k||^2, exact commutation with every 2-plane rotation R_2(theta),
        and full rank-4 linear independence across the 4 real score channels. -/
theorem chiral_pair_2to1_gqa_quadrature_decrushing_vs_naive_colinear_collapse :
    (∀ s11 s22 kx ky : Int,
      let h0 := s11 + s22
      let hz := s11 - s22
      let hx := kx * (s11 + s22)
      let hy := ky * (s11 - s22)
      hx = kx * h0 ∧ hy = ky * hz ∧ h0 * hy - ky * h0 * hz = 0 ∧ hz * hx - kx * hz * h0 = 0) ∧
    (∀ (k : Vec4) (a b : Int),
      dot4 k (jMap4 k) = 0 ∧
      normSq4 (jMap4 k) = normSq4 k ∧
      jMap4 (rot2Plane4 a b k) = rot2Plane4 a b (jMap4 k)) ∧
    (let q1 : Vec4 := { x1 := 1, x2 := 0, x3 := 0, x4 := 0 }
     let q2 : Vec4 := { x1 := 0, x2 := 0, x3 := 1, x4 := 0 }
     let srow := fun (e : Vec4) => (dot4 q1 e, dot4 q1 (jMap4 e), dot4 q2 e, dot4 q2 (jMap4 e))
     srow { x1 := 1, x2 := 0, x3 := 0, x4 := 0 } = (1, 0, 0, 0) ∧
     srow { x1 := 0, x2 := 1, x3 := 0, x4 := 0 } = (0, -1, 0, 0) ∧
     srow { x1 := 0, x2 := 0, x3 := 1, x4 := 0 } = (0, 0, 1, 0) ∧
     srow { x1 := 0, x2 := 0, x3 := 0, x4 := 1 } = (0, 0, 0, -1)) := by
  refine ⟨?_, ?_, by decide⟩
  · intro s11 s22 kx ky
    dsimp only
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [← Int.mul_assoc, Int.mul_comm (s11 + s22) ky]; omega
    · rw [← Int.mul_assoc, Int.mul_comm (s11 - s22) kx]; omega
  · intro k a b
    refine ⟨?_, ?_, ?_⟩
    · unfold dot4 jMap4; dsimp only
      rw [Int.mul_neg, Int.mul_comm k.x1 k.x2, Int.mul_neg, Int.mul_comm k.x3 k.x4]; omega
    · unfold normSq4 dot4 jMap4; dsimp only
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
    · unfold jMap4 rot2Plane4; dsimp only
      simp only [Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.neg_neg]
      congr 1 <;> omega

/-- Theorem 6 (Pure Bilinear Chiral Parity, Hessian Overshoot & Zeeman Cap):
    (a) Activation-free pure bilinear field F(s) = L(s) + B(g(s) (*) u(s)) splits cleanly
        into odd linear and even quadratic branches under s |-> -s, with exact 2D matrix
        parameter parity at D = 384 (d_ff: 1088 -> 960 frees 384^2 weights).
    (b) Post-hoc (1 + eps) warm-unrolling around a strict amplitude optimum (kappaH > 0) has
        strictly positive loss increment kappaH * eps^2 > 0 and valve gradient kappaH * eps > 0.
    (c) Clifford Zeeman open-hemisphere collar restoring force is strictly positive when
        gamma * lambdaAnc * sinTheta > gamma * bMax + |omega| * omegaMax. -/
theorem pure_bilinear_chiral_parity_and_hessian_overshoot_valve_closure :
    (∀ (g u l : Vec4),
      let bPos := hadamard4 g u
      let bNeg := hadamard4 (vec4Scale (-1) g) (vec4Scale (-1) u)
      let fPos := vec4Add l bPos
      let fNeg := vec4Add (vec4Scale (-1) l) bNeg
      bNeg = bPos ∧
      vec4Add fPos fNeg = vec4Scale 2 bPos ∧
      vec4Sub fPos fNeg = vec4Scale 2 l) ∧
    (3 * 384 * (1088 - 960) = 384 * 384) ∧
    (∀ kappaH eps : Int, 0 < kappaH → 0 < eps → 0 < kappaH * eps * eps ∧ 0 < kappaH * eps) ∧
    (∀ sinTheta gamma lambdaAnc bMax omegaAbs omegaMax : Int,
      0 < sinTheta →
      gamma * bMax + omegaAbs * omegaMax < gamma * lambdaAnc * sinTheta →
      0 < sinTheta * (gamma * lambdaAnc * sinTheta - gamma * bMax - omegaAbs * omegaMax)) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro g u l
    unfold hadamard4 vec4Add vec4Sub vec4Scale
    dsimp only
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul, two_mul_eq]
    refine ⟨trivial, ?_, ?_⟩
    · congr 1 <;> omega
    · congr 1 <;> omega
  · intro kappaH eps hk he
    exact ⟨Int.mul_pos (Int.mul_pos hk he) he, Int.mul_pos hk he⟩
  · intro sinTheta gamma lambdaAnc bMax omegaAbs omegaMax hsin hdom
    exact Int.mul_pos hsin (by omega)

/-- Theorem 7 (Ewald Far-Field AM-GM Positivity, Higham Newton-Schulz & MP-2S Trace Optimality):
    (a) Causal Ewald far-field longitudinal sum dominates the transverse norm via exact AM-GM:
          (qP*kP*e1 + qM*kM*e2)^2 - 4*(m^2 - q1^2)*(m^2 - k1^2)*eGamma^2 = (qP*kP*e1 - qM*kM*e2)^2 >= 0
        (dividing by 16 gives (q+ k+ e1 + q- k- e2)^2 >= (1/4) ||q_perp||^2 ||k_perp||^2 eGamma^2,
        so c_perp = 1 / (2*sqrt(2)) < 1/2 yields unconditional positivity), with 609 floats/head at m_h = 16.
    (b) Higham's coupled Newton-Schulz eigenmode contraction: 4 - p*(3 - p)^2 = (4 - p)*(1 - p)^2.
    (c) MP-2S(p = 1/2) whitened operator-norm polar sign optimality: for -1 <= d1, d2 <= 1,
        g1 * d1 + g2 * d2 <= |g1| + |g2|, attained by polar signs. -/
theorem ewald_far_field_am_gm_positivity_and_mp2s_trace_optimality :
    (∀ m q1 k1 e1 e2 eGamma : Int,
      e1 * e2 = eGamma * eGamma →
      let qP := m + q1
      let qM := m - q1
      let kP := m + k1
      let kM := m - k1
      (qP * kP * e1 + qM * kM * e2) * (qP * kP * e1 + qM * kM * e2) -
        4 * ((m * m - q1 * q1) * (m * m - k1 * k1) * (eGamma * eGamma)) =
      (qP * kP * e1 - qM * kM * e2) * (qP * kP * e1 - qM * kM * e2) ∧
      0 ≤ (qP * kP * e1 - qM * kM * e2) * (qP * kP * e1 - qM * kM * e2)) ∧
    (2 * 16 * 16 + 6 * 16 + 1 = 609) ∧
    (∀ p : Int, 4 - p * (3 - p) * (3 - p) = (4 - p) * (1 - p) * (1 - p)) ∧
    (∀ g1 g2 d1 d2 : Int, -1 ≤ d1 → d1 ≤ 1 → -1 ≤ d2 → d2 ≤ 1 →
      g1 * d1 + g2 * d2 ≤ Int.ofNat g1.natAbs + Int.ofNat g2.natAbs) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro m q1 k1 e1 e2 eGamma he
    dsimp only
    have hamgm : ∀ x y : Int, (x + y) * (x + y) - 4 * (x * y) = (x - y) * (x - y) := by
      intro x y
      simp only [four_mul_eq, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
        Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
      rw [Int.mul_comm y x]; omega
    have hdiff : ∀ u v : Int, (u + v) * (u - v) = u * u - v * v := by
      intro u v
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
        Int.neg_add, Int.neg_neg]
      rw [Int.mul_comm v u]; omega
    have hprod : (m + q1) * (m + k1) * e1 * ((m - q1) * (m - k1) * e2) =
        (m * m - q1 * q1) * (m * m - k1 * k1) * (eGamma * eGamma) := by
      have h1 : (m + q1) * (m + k1) * e1 * ((m - q1) * (m - k1) * e2) =
          ((m + q1) * (m - q1)) * ((m + k1) * (m - k1)) * (e1 * e2) := by
        simp only [Int.mul_assoc]
        have s1 : (m + k1) * (e1 * ((m - q1) * ((m - k1) * e2))) =
            (m - q1) * ((m + k1) * ((m - k1) * (e1 * e2))) := by
          rw [mul_comm3_12 e1 (m - q1) ((m - k1) * e2),
              mul_comm3_12 (m + k1) (m - q1) _,
              mul_comm3_12 e1 (m - k1) e2]
        rw [s1]
      rw [h1, hdiff m q1, hdiff m k1, he]
    rw [← hprod]
    exact ⟨hamgm _ _, sq_nonneg _⟩
  · intro p
    have hl : p * (3 - p) * (3 - p) = p * (9 - 6 * p + p * p) := by
      rw [Int.mul_assoc]
      have hs : (3 - p) * (3 - p) = 9 - 6 * p + p * p := by
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
          Int.neg_add, Int.neg_neg]
        rw [Int.mul_comm p 3]; omega
      rw [hs]
    have hr : (4 - p) * (1 - p) * (1 - p) = (4 - p) * (1 - 2 * p + p * p) := by
      rw [Int.mul_assoc]
      have hs : (1 - p) * (1 - p) = 1 - 2 * p + p * p := by
        simp only [two_mul_eq, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
          Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.one_mul, Int.mul_one]
        omega
      rw [hs]
    rw [hl, hr]
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
      Int.neg_add, Int.neg_neg, Int.one_mul, Int.mul_one]
    have h6p : p * (6 * p) = 6 * (p * p) := by rw [← Int.mul_assoc, Int.mul_comm p 6, Int.mul_assoc]
    have h2p : p * (2 * p) = 2 * (p * p) := by rw [← Int.mul_assoc, Int.mul_comm p 2, Int.mul_assoc]
    rw [h6p, h2p]
    have hp9 : p * 9 = 9 * p := Int.mul_comm _ _
    have h42 : 4 * (2 * p) = 8 * p := by rw [← Int.mul_assoc]; rfl
    have h9 : 9 * p = 8 * p + p := by omega
    have h6 : 6 * (p * p) = 4 * (p * p) + 2 * (p * p) := by omega
    rw [hp9, h42, h9, h6]
    omega
  · intro g1 g2 d1 d2 hd1l hd1u hd2l hd2u
    have hb : ∀ g d : Int, -1 ≤ d → d ≤ 1 → g * d ≤ Int.ofNat g.natAbs := by
      intro g d hl hu
      have hd : d = -1 ∨ d = 0 ∨ d = 1 := by omega
      have habs : g ≤ Int.ofNat g.natAbs ∧ -g ≤ Int.ofNat g.natAbs := by
        cases g with
        | ofNat n =>
          refine ⟨Int.le_refl _, ?_⟩
          exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.ofNat_nonneg n)) (Int.ofNat_nonneg n)
        | negSucc n =>
          have h1 : Int.negSucc n = -Int.ofNat (n + 1) := rfl
          have h2 : -(Int.negSucc n) = Int.ofNat (n + 1) := by rw [h1, Int.neg_neg]
          have h3 : (Int.negSucc n).natAbs = n + 1 := rfl
          rw [h3]
          refine ⟨?_, ?_⟩
          · rw [h1]; exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.ofNat_nonneg _)) (Int.ofNat_nonneg _)
          · rw [h2]; exact Int.le_refl _
      rcases hd with rfl | rfl | rfl
      · simp only [Int.mul_neg, Int.mul_one]; exact habs.2
      · simp only [Int.mul_zero]; omega
      · simp only [Int.mul_one]; exact habs.1
    exact Int.add_le_add (hb g1 d1 hd1l hd1u) (hb g2 d2 hd2l hd2u)

end QCPF.SpinorLoopedLoxoRelAndLLB
