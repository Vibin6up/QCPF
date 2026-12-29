-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes the L=8 co-prime RNS-FHRR phase clock period & CRT collision-freedom.

namespace Holofield.RNSClockPeriod

def rnsPeriod : Nat := 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23

/-- Exact product of the 8 odd prime clock moduli {3, 5, 7, 11, 13, 17, 19, 23}. -/
theorem rns_period_exact : rnsPeriod = 111546435 := by
  native_decide

/-- Exact LCM matches the full product because all 8 moduli are pairwise co-prime primes. -/
theorem rns_lcm_exact :
    Nat.lcm 3 (Nat.lcm 5 (Nat.lcm 7 (Nat.lcm 11 (Nat.lcm 13 (Nat.lcm 17 (Nat.lcm 19 23)))))) =
      111546435 := by
  native_decide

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
      _ = a * (p : Int) * ((q : Int) * (kq : Int)) + b * (q : Int) * (n : Int) := by
        exact congrArg (fun x => a * (p : Int) * x + b * (q : Int) * (n : Int)) h1
      _ = a * (p : Int) * ((q : Int) * (kq : Int)) + b * (q : Int) * ((p : Int) * (kp : Int)) := by
        exact congrArg (fun x => a * (p : Int) * ((q : Int) * (kq : Int)) + b * (q : Int) * x) h2
      _ = ((p * q : Nat) : Int) * (a * (kq : Int) + b * (kp : Int)) := by
        rw [Int.ofNat_mul]
        simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact nat_dvd_of_int_eq hn_int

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
  have b1 : (2 : Int) * 3 + (-1 : Int) * 5 = 1 := by native_decide
  have b2 : (1 : Int) * 15 + (-2 : Int) * 7 = 1 := by native_decide
  have b3 : (2 : Int) * 105 + (-19 : Int) * 11 = 1 := by native_decide
  have b4 : (6 : Int) * 1155 + (-533 : Int) * 13 = 1 := by native_decide
  have b5 : (-4 : Int) * 15015 + (3533 : Int) * 17 = 1 := by native_decide
  have b6 : (-2 : Int) * 255255 + (26869 : Int) * 19 = 1 := by native_decide
  have b7 : (-6 : Int) * 4849845 + (1265177 : Int) * 23 = 1 := by native_decide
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

-- Anti-vacuity concrete witness
example : (12345678 : Nat) < rnsPeriod := by native_decide

end Holofield.RNSClockPeriod
