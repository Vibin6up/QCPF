-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes AlphaEdit orthogonal nullspace zero-interference & Dual GradMax zero-shock birth.

namespace Holofield.JointNullspace

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def vecAdd : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

def vecScale (s : Int) : List Int → List Int
  | [] => []
  | a :: as => (s * a) :: vecScale s as

theorem vecScale_length (s : Int) : ∀ v : List Int, (vecScale s v).length = v.length
  | [] => rfl
  | _ :: vs => by simp [vecScale, vecScale_length s vs]

theorem dot_scale_left (s : Int) : ∀ (u v : List Int), dot (vecScale s u) v = s * dot u v
  | [], _ => by simp [vecScale, dot]
  | _ :: _, [] => by simp [vecScale, dot]
  | a :: as, b :: bs => by
    simp only [vecScale, dot, dot_scale_left s as bs, Int.mul_add, Int.mul_assoc]

theorem dot_add_left : ∀ (u v p : List Int), u.length = v.length →
    dot (vecAdd u v) p = dot u p + dot v p
  | [], [], _, _ => by simp [vecAdd, dot]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | a :: as, b :: bs, [], _ => by simp [vecAdd, dot]
  | a :: as, b :: bs, c :: cs, h => by
    have h_tail : as.length = bs.length := by simpa using h
    simp only [vecAdd, dot, dot_add_left as bs cs h_tail, Int.add_mul]
    omega

/-- Any rank-1 update along k_proj orthogonal to protected key p causes zero drift on p. -/
theorem alphaedit_zero_interference (w k_proj p : List Int) (e : Int)
    (h_len : w.length = k_proj.length) (h_orth : dot k_proj p = 0) :
    dot (vecAdd w (vecScale e k_proj)) p = dot w p := by
  have h_len' : w.length = (vecScale e k_proj).length := by
    rw [vecScale_length, h_len]
  rw [dot_add_left w (vecScale e k_proj) p h_len', dot_scale_left, h_orth]
  simp

/-- Dual GradMax initializes W_out = 0 for dormant slots, guaranteeing exact 0 Step-0 shock. -/
theorem dual_gradmax_zero_step0_shock (base_out new_state : Int) :
    base_out + 0 * new_state = base_out := by
  simp

-- Anti-vacuity concrete nontrivial witness
example :
    dot (vecAdd [3, -1, 4] (vecScale 7 [1, -1, 0])) [2, 2, 5] = dot [3, -1, 4] [2, 2, 5] := by
  apply alphaedit_zero_interference
  · decide
  · decide

end Holofield.JointNullspace
