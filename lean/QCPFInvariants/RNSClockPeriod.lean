-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes the L=8 co-prime RNS-FHRR phase clock period, CRT collision-freedom,
-- 6-of-8 Redundant-Prime CRT erasure recovery ("Finite Multiplicity One"), and
-- 7-of-8 single-prime corruption localization/error-correction uniqueness.

namespace QCPF.RNSClockPeriod

def rnsPeriod : Nat := 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23

/-- Exact product of the 8 odd prime clock moduli {3, 5, 7, 11, 13, 17, 19, 23}. -/
theorem rns_period_exact : rnsPeriod = 111546435 := by
  decide

/-- Exact LCM matches the full product because all 8 moduli are pairwise co-prime primes. -/
theorem rns_lcm_exact :
    Nat.lcm 3 (Nat.lcm 5 (Nat.lcm 7 (Nat.lcm 11 (Nat.lcm 13 (Nat.lcm 17 (Nat.lcm 19 23)))))) =
      111546435 := by
  decide

/-- Minimum product of any 6 of the 8 odd prime moduli {3, 5, 7, 11, 13, 17, 19, 23}. -/
def rrnsCorePeriod : Nat := 3 * 5 * 7 * 11 * 13 * 17

/-- Core Redundant-RNS (RRNS) horizon supporting 2-prime erasure / 1-prime corruption recovery. -/
theorem rrns_min_six_prime_period : rrnsCorePeriod = 255255 := by
  decide

private theorem dvd_sub_of_mod_eq {a b m : Nat} (hle : b ≤ a) (h : a % m = b % m) :
    m ∣ (a - b) := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  by_cases hm : m = 0
  · subst hm; simp at h; subst h; exact ⟨0, by simp⟩
  · have hq : b / m ≤ a / m := by
      cases Nat.lt_or_ge (a / m) (b / m) with
      | inl hlt =>
        have hmul : m * (a / m + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        have hmod : a % m < m := Nat.mod_lt a (Nat.pos_of_ne_zero hm)
        omega
      | inr hge => exact hge
    refine ⟨a / m - b / m, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

private theorem nat_dvd_of_int_eq {m n : Nat} {z : Int} (h : (n : Int) = (m : Int) * z) :
    m ∣ n := by
  refine ⟨z.natAbs, ?_⟩
  have h1 : ((n : Int).natAbs) = (((m : Int) * z).natAbs) := congrArg Int.natAbs h
  rw [Int.natAbs_ofNat, Int.natAbs_mul, Int.natAbs_ofNat] at h1
  exact h1

/-- If a*p + b*q = 1 (explicit Bezout witness), p ∣ n ∧ q ∣ n → p * q ∣ n. -/
private theorem mul_dvd_of_bezout {p q n : Nat} (a b : Int)
    (hbez : a * (p : Int) + b * (q : Int) = 1)
    (hp : p ∣ n) (hq : q ∣ n) :
    p * q ∣ n := by
  rcases hp with ⟨kp, hkp⟩
  rcases hq with ⟨kq, hkq⟩
  have h1 : (n : Int) = (q : Int) * (kq : Int) := by exact_mod_cast hkq
  have h2 : (n : Int) = (p : Int) * (kp : Int) := by exact_mod_cast hkp
  have hn_int : (n : Int) = ((p * q : Nat) : Int) * (a * (kq : Int) + b * (kp : Int)) := by
    calc
      (n : Int) = (a * (p : Int) + b * (q : Int)) * (n : Int) := by rw [hbez]; simp
      _ = a * (p : Int) * (n : Int) + b * (q : Int) * (n : Int) := by rw [Int.add_mul]
      _ = a * (p : Int) * ((q : Int) * (kq : Int)) + b * (q : Int) * (n : Int) :=
        congrArg (fun x => a * (p : Int) * x + b * (q : Int) * (n : Int)) h1
      _ = a * (p : Int) * ((q : Int) * (kq : Int)) + b * (q : Int) * ((p : Int) * (kp : Int)) :=
        congrArg (fun x => a * (p : Int) * ((q : Int) * (kq : Int)) + b * (q : Int) * x) h2
      _ = ((p * q : Nat) : Int) * (a * (kq : Int) + b * (kp : Int)) := by
        rw [Int.ofNat_mul]
        simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact nat_dvd_of_int_eq hn_int

private theorem mul_dvd_of_dvd_bezout {acc bigM q n : Nat} (a b : Int)
    (hdiv : acc ∣ bigM)
    (hbez : a * (bigM : Int) + b * (q : Int) = 1)
    (hacc : acc ∣ n) (hq : q ∣ n) :
    acc * q ∣ n := by
  rcases hdiv with ⟨k, hk⟩
  have hbez' : (a * (k : Int)) * (acc : Int) + b * (q : Int) = 1 := by
    have hm : (bigM : Int) = (acc : Int) * (k : Int) := by exact_mod_cast hk
    calc
      (a * (k : Int)) * (acc : Int) + b * (q : Int)
          = a * ((acc : Int) * (k : Int)) + b * (q : Int) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = a * (bigM : Int) + b * (q : Int) := by rw [← hm]
      _ = 1 := hbez
  exact mul_dvd_of_bezout (a * (k : Int)) b hbez' hacc hq

private theorem eq_zero_of_dvd_lt {m d : Nat} (hd : m ∣ d) (hlt : d < m) : d = 0 := by
  rcases hd with ⟨k, hk⟩
  cases k with
  | zero => simp at hk; exact hk
  | succ k' =>
    have hge : m ≤ m * (k' + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k')
    omega

private theorem crt_zero_of_all_mod_eq {d : Nat} (hlt : d < 111546435)
    (d3 : 3 ∣ d) (d5 : 5 ∣ d) (d7 : 7 ∣ d) (d11 : 11 ∣ d)
    (d13 : 13 ∣ d) (d17 : 17 ∣ d) (d19 : 19 ∣ d) (d23 : 23 ∣ d) :
    d = 0 := by
  have b1 : (2 : Int) * 3 + (-1 : Int) * 5 = 1 := by decide
  have b2 : (1 : Int) * 15 + (-2 : Int) * 7 = 1 := by decide
  have b3 : (2 : Int) * 105 + (-19 : Int) * 11 = 1 := by decide
  have b4 : (6 : Int) * 1155 + (-533 : Int) * 13 = 1 := by decide
  have b5 : (-4 : Int) * 15015 + (3533 : Int) * 17 = 1 := by decide
  have b6 : (-2 : Int) * 255255 + (26869 : Int) * 19 = 1 := by decide
  have b7 : (-6 : Int) * 4849845 + (1265177 : Int) * 23 = 1 := by decide
  have d15 : 15 ∣ d := mul_dvd_of_bezout 2 (-1) b1 d3 d5
  have d105 : 105 ∣ d := mul_dvd_of_bezout 1 (-2) b2 d15 d7
  have d1155 : 1155 ∣ d := mul_dvd_of_bezout 2 (-19) b3 d105 d11
  have d15015 : 15015 ∣ d := mul_dvd_of_bezout 6 (-533) b4 d1155 d13
  have d255255 : 255255 ∣ d := mul_dvd_of_bezout (-4) 3533 b5 d15015 d17
  have d4849845 : 4849845 ∣ d := mul_dvd_of_bezout (-2) 26869 b6 d255255 d19
  have dall : 111546435 ∣ d := mul_dvd_of_bezout (-6) 1265177 b7 d4849845 d23
  exact eq_zero_of_dvd_lt dall hlt

/-- Chinese Remainder Theorem collision-freedom across [0, 111,546,435). -/
theorem rns_crt_collision_free (t1 t2 : Nat)
    (h1 : t1 < 111546435) (h2 : t2 < 111546435)
    (m3 : t1 % 3 = t2 % 3) (m5 : t1 % 5 = t2 % 5)
    (m7 : t1 % 7 = t2 % 7) (m11 : t1 % 11 = t2 % 11)
    (m13 : t1 % 13 = t2 % 13) (m17 : t1 % 17 = t2 % 17)
    (m19 : t1 % 19 = t2 % 19) (m23 : t1 % 23 = t2 % 23) :
    t1 = t2 := by
  cases Nat.le_total t2 t1 with
  | inl hle =>
    have hsub_lt : t1 - t2 < 111546435 := Nat.lt_of_le_of_lt (Nat.sub_le t1 t2) h1
    have hz : t1 - t2 = 0 := crt_zero_of_all_mod_eq hsub_lt
      (dvd_sub_of_mod_eq hle m3) (dvd_sub_of_mod_eq hle m5)
      (dvd_sub_of_mod_eq hle m7) (dvd_sub_of_mod_eq hle m11)
      (dvd_sub_of_mod_eq hle m13) (dvd_sub_of_mod_eq hle m17)
      (dvd_sub_of_mod_eq hle m19) (dvd_sub_of_mod_eq hle m23)
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hz) hle
  | inr hle' =>
    have hsub_lt : t2 - t1 < 111546435 := Nat.lt_of_le_of_lt (Nat.sub_le t2 t1) h2
    have hz : t2 - t1 = 0 := crt_zero_of_all_mod_eq hsub_lt
      (dvd_sub_of_mod_eq hle' m3.symm) (dvd_sub_of_mod_eq hle' m5.symm)
      (dvd_sub_of_mod_eq hle' m7.symm) (dvd_sub_of_mod_eq hle' m11.symm)
      (dvd_sub_of_mod_eq hle' m13.symm) (dvd_sub_of_mod_eq hle' m17.symm)
      (dvd_sub_of_mod_eq hle' m19.symm) (dvd_sub_of_mod_eq hle' m23.symm)
    exact Nat.le_antisymm hle' (Nat.sub_eq_zero_iff_le.mp hz)

def agreeCount8 (t1 t2 : Nat) : Nat :=
  (if t1 % 3 == t2 % 3 then 1 else 0) +
  (if t1 % 5 == t2 % 5 then 1 else 0) +
  (if t1 % 7 == t2 % 7 then 1 else 0) +
  (if t1 % 11 == t2 % 11 then 1 else 0) +
  (if t1 % 13 == t2 % 13 then 1 else 0) +
  (if t1 % 17 == t2 % 17 then 1 else 0) +
  (if t1 % 19 == t2 % 19 then 1 else 0) +
  (if t1 % 23 == t2 % 23 then 1 else 0)

private theorem beq_mod_comm (a b m : Nat) :
    (if a % m == b % m then 1 else 0) = (if b % m == a % m then 1 else 0) := by
  by_cases h : a % m = b % m
  · simp [h]
  · have h' : b % m ≠ a % m := fun e => h e.symm
    simp [h, h']

private theorem agreeCount8_comm (a b : Nat) : agreeCount8 a b = agreeCount8 b a := by
  unfold agreeCount8
  rw [beq_mod_comm a b 3, beq_mod_comm a b 5, beq_mod_comm a b 7, beq_mod_comm a b 11,
      beq_mod_comm a b 13, beq_mod_comm a b 17, beq_mod_comm a b 19, beq_mod_comm a b 23]

def maskProd8 (b3 b5 b7 b11 b13 b17 b19 b23 : Bool) : Nat :=
  ((((((((if b3 then 3 else 1) *
    (if b5 then 5 else 1)) *
    (if b7 then 7 else 1)) *
    (if b11 then 11 else 1)) *
    (if b13 then 13 else 1)) *
    (if b17 then 17 else 1)) *
    (if b19 then 19 else 1)) *
    (if b23 then 23 else 1))

def maskCount8 (b3 b5 b7 b11 b13 b17 b19 b23 : Bool) : Nat :=
  (if b3 then 1 else 0) + (if b5 then 1 else 0) + (if b7 then 1 else 0) +
  (if b11 then 1 else 0) + (if b13 then 1 else 0) + (if b17 then 1 else 0) +
  (if b19 then 1 else 0) + (if b23 then 1 else 0)

private theorem maskProd8_ge_255255 :
    ∀ (b3 b5 b7 b11 b13 b17 b19 b23 : Bool),
      6 ≤ maskCount8 b3 b5 b7 b11 b13 b17 b19 b23 →
      255255 ≤ maskProd8 b3 b5 b7 b11 b13 b17 b19 b23 := by
  intro b3 b5 b7 b11 b13 b17 b19 b23 h
  cases b3 <;> cases b5 <;> cases b7 <;> cases b11 <;>
    cases b13 <;> cases b17 <;> cases b19 <;> cases b23 <;>
    simp [maskCount8, maskProd8] at h ⊢

private theorem step_opt_dvd {acc bigM p d : Nat} (a b : Int) (bp : Bool)
    (hdivM : acc ∣ bigM)
    (hbez : a * (bigM : Int) + b * (p : Int) = 1)
    (hacc : acc ∣ d)
    (hp : bp = true → p ∣ d) :
    (acc * (if bp then p else 1)) ∣ d ∧ (acc * (if bp then p else 1)) ∣ (bigM * p) := by
  cases bp with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.mul_one]
    rcases hdivM with ⟨k, hk⟩
    exact ⟨hacc, ⟨k * p, by rw [hk, Nat.mul_assoc]⟩⟩
  | true =>
    simp only [ite_true]
    refine ⟨mul_dvd_of_dvd_bezout a b hdivM hbez hacc (hp rfl), ?_⟩
    rcases hdivM with ⟨k, hk⟩
    exact ⟨k, by rw [hk]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩

/-- Redundant-Prime CRT ("Finite Multiplicity One"): on [0, 255,255), agreement on ANY 6 of the
    8 prime channels (arbitrary 2-prime erasure/dropout) uniquely identifies the timestamp. -/
theorem rrns_any_6_of_8_collision_free (t1 t2 : Nat)
    (h1 : t1 < 255255) (h2 : t2 < 255255)
    (h6 : 6 ≤ agreeCount8 t1 t2) :
    t1 = t2 := by
  have b1 : (2 : Int) * 3 + (-1 : Int) * 5 = 1 := by decide
  have b2 : (1 : Int) * 15 + (-2 : Int) * 7 = 1 := by decide
  have b3 : (2 : Int) * 105 + (-19 : Int) * 11 = 1 := by decide
  have b4 : (6 : Int) * 1155 + (-533 : Int) * 13 = 1 := by decide
  have b5 : (-4 : Int) * 15015 + (3533 : Int) * 17 = 1 := by decide
  have b6 : (-2 : Int) * 255255 + (26869 : Int) * 19 = 1 := by decide
  have b7 : (-6 : Int) * 4849845 + (1265177 : Int) * 23 = 1 := by decide
  have helper : ∀ {a b : Nat}, b ≤ a → a < 255255 → 6 ≤ agreeCount8 a b → a - b = 0 := by
    intro a b hle ha hcnt
    let c3 : Bool := a % 3 == b % 3
    let c5 : Bool := a % 5 == b % 5
    let c7 : Bool := a % 7 == b % 7
    let c11 : Bool := a % 11 == b % 11
    let c13 : Bool := a % 13 == b % 13
    let c17 : Bool := a % 17 == b % 17
    let c19 : Bool := a % 19 == b % 19
    let c23 : Bool := a % 23 == b % 23
    have hc : 6 ≤ maskCount8 c3 c5 c7 c11 c13 c17 c19 c23 := hcnt
    have hge : 255255 ≤ maskProd8 c3 c5 c7 c11 c13 c17 c19 c23 :=
      maskProd8_ge_255255 c3 c5 c7 c11 c13 c17 c19 c23 hc
    have s3 : (if c3 then 3 else 1) ∣ (a - b) ∧ (if c3 then 3 else 1) ∣ 3 := by
      cases hc3 : c3 with
      | false => exact ⟨Nat.one_dvd _, Nat.one_dvd _⟩
      | true =>
        have hm : a % 3 = b % 3 := eq_of_beq hc3
        exact ⟨dvd_sub_of_mod_eq hle hm, Nat.dvd_refl 3⟩
    have s5 := step_opt_dvd 2 (-1) c5 s3.2 b1 s3.1 (fun h => dvd_sub_of_mod_eq hle (eq_of_beq h))
    have s7 := step_opt_dvd 1 (-2) c7 s5.2 b2 s5.1 (fun h => dvd_sub_of_mod_eq hle (eq_of_beq h))
    have s11 := step_opt_dvd 2 (-19) c11 s7.2 b3 s7.1 (fun h => dvd_sub_of_mod_eq hle (eq_of_beq h))
    have s13 := step_opt_dvd 6 (-533) c13 s11.2 b4 s11.1 (fun h => dvd_sub_of_mod_eq hle (eq_of_beq h))
    have s17 := step_opt_dvd (-4) 3533 c17 s13.2 b5 s13.1 (fun h => dvd_sub_of_mod_eq hle (eq_of_beq h))
    have s19 := step_opt_dvd (-2) 26869 c19 s17.2 b6 s17.1 (fun h => dvd_sub_of_mod_eq hle (eq_of_beq h))
    have s23 := step_opt_dvd (-6) 1265177 c23 s19.2 b7 s19.1 (fun h => dvd_sub_of_mod_eq hle (eq_of_beq h))
    have hdvd : maskProd8 c3 c5 c7 c11 c13 c17 c19 c23 ∣ (a - b) := s23.1
    have hlt : a - b < maskProd8 c3 c5 c7 c11 c13 c17 c19 c23 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha) hge
    exact eq_zero_of_dvd_lt hdvd hlt
  cases Nat.le_total t2 t1 with
  | inl hle =>
    have hz := helper hle h1 h6
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hz) hle
  | inr hle' =>
    have hsym := agreeCount8_comm t1 t2
    rw [hsym] at h6
    have hz := helper hle' h2 h6
    exact Nat.le_antisymm hle' (Nat.sub_eq_zero_iff_le.mp hz)

def recvAgreeCount8 (t r3 r5 r7 r11 r13 r17 r19 r23 : Nat) : Nat :=
  (if t % 3 == r3 then 1 else 0) +
  (if t % 5 == r5 then 1 else 0) +
  (if t % 7 == r7 then 1 else 0) +
  (if t % 11 == r11 then 1 else 0) +
  (if t % 13 == r13 then 1 else 0) +
  (if t % 17 == r17 then 1 else 0) +
  (if t % 19 == r19 then 1 else 0) +
  (if t % 23 == r23 then 1 else 0)

/-- Single-Prime Error-Correction Uniqueness (d_min = 3): any received 8-residue vector with at
    most 1 corrupted prime channel matches at most ONE valid timestamp in [0, 255,255). -/
theorem rrns_single_error_unique_correction (t1 t2 r3 r5 r7 r11 r13 r17 r19 r23 : Nat)
    (h1 : t1 < 255255) (h2 : t2 < 255255)
    (a1 : 7 ≤ recvAgreeCount8 t1 r3 r5 r7 r11 r13 r17 r19 r23)
    (a2 : 7 ≤ recvAgreeCount8 t2 r3 r5 r7 r11 r13 r17 r19 r23) :
    t1 = t2 := by
  have hpigeon : ∀ {u v r m : Nat},
      (if u % m == r then 1 else 0) + (if v % m == r then 1 else 0) ≤
      1 + (if u % m == v % m then 1 else 0) := by
    intro u v r m
    by_cases e1 : u % m = r <;> by_cases e2 : v % m = r
    · subst e1; simp [e2]
    · simp [e1, e2]
    · simp [e1, e2]
    · simp [e1, e2]
  have p3 := @hpigeon t1 t2 r3 3
  have p5 := @hpigeon t1 t2 r5 5
  have p7 := @hpigeon t1 t2 r7 7
  have p11 := @hpigeon t1 t2 r11 11
  have p13 := @hpigeon t1 t2 r13 13
  have p17 := @hpigeon t1 t2 r17 17
  have p19 := @hpigeon t1 t2 r19 19
  have p23 := @hpigeon t1 t2 r23 23
  have h6 : 6 ≤ agreeCount8 t1 t2 := by
    unfold recvAgreeCount8 at a1 a2
    unfold agreeCount8
    omega
  exact rrns_any_6_of_8_collision_free t1 t2 h1 h2 h6

-- Anti-vacuity concrete witness
example : (12345678 : Nat) < rnsPeriod := by decide

end QCPF.RNSClockPeriod
