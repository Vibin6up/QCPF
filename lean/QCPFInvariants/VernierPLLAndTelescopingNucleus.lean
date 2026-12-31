-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes clean-room mathematical invariants for:
--   1. Survival-threshold bond extinction vs. persistent linear leaky echo tails
--   2. High-jitter Debye-Waller comb release (graceful drop-to-silence on fast combs)
--   3. Zero-SFU Phase-Locked Loop (PLL) blind tempo-stretch error contraction
--   4. Mod-12 counter-rotating shell confinement of primes p >= 5 into {1, 5, 7, 11}
--   5. Telescoping cycle-close SU(2) nucleus promotion & exact reversible unbinding to t = 0

namespace QCPF.VernierPLLAndTelescopingNucleus

def leakyStep (w echo : Int) : Int := w + echo

def survStep (theta b corr : Int) : Int :=
  if corr ≤ theta then 0 else b + (corr - theta)

/-- Theorem 1 (Survival-Threshold Bond Extinction vs. Leaky Tail): a linear leaky accumulator
    retains positive energy (>= 1) on every sub-threshold echo, whereas a survival-thresholded
    bond extinguishes sub-threshold decoys identically to 0 while growing strictly on true locks. -/
theorem survival_threshold_extinguishes_echo_vs_leaky_tail
    (theta w b echo corr : Int)
    (hw : 0 ≤ w) (he : 1 ≤ echo) (hsub : echo ≤ theta) (hsup : theta < corr) :
    1 ≤ leakyStep w echo ∧
    survStep theta b echo = 0 ∧
    b < survStep theta b corr := by
  unfold leakyStep survStep
  refine ⟨by omega, ?_, ?_⟩
  · simp [hsub]
  · have hnot : ¬ (corr ≤ theta) := by omega
    simp [hnot]
    omega

def rnsPrimes : List Nat := [3, 5, 7, 11, 13, 17, 19, 23]

def activeCombCount (j : Nat) : Nat :=
  (rnsPrimes.filter (fun p => 2 * j < p)).length

def activeVernierSpan (j : Nat) : Nat :=
  (rnsPrimes.filter (fun p => 2 * j < p)).foldl (· * ·) 1

/-- Theorem 2 (Jitter-Washout Selective Comb Release): across the 8 coprime RNS combs {3..23},
    low jitter keeps all 8 combs locked (111,546,435 span); moderate jitter releases fast combs
    {3, 5} cleanly (leaving 6 slow combs, 7,436,429 span); extreme jitter drops all 8 combs to
    silence (0 active, span 1) instead of emitting wrapped false CRT periods. -/
theorem jitter_washout_selective_comb_release :
    activeCombCount 1 = 8 ∧ activeVernierSpan 1 = 111546435 ∧
    activeCombCount 3 = 6 ∧ activeVernierSpan 3 = 7436429 ∧
    activeCombCount 12 = 0 ∧ activeVernierSpan 12 = 1 := by
  decide

def pllStep (m k omega omegaTrue : Int) : Int :=
  (m - k) * omega + k * omegaTrue

/-- Theorem 3 (Zero-SFU PLL Tempo-Stretch Contraction): a rational phase-locked loop update
    fixes the true tempo exactly and strictly contracts tempo error on every tick whenever
    0 < k <= m. -/
theorem zero_sfu_pll_tempo_stretch_contraction
    (m k omega omegaTrue : Int)
    (hkpos : 0 < k) (hkm : k ≤ m) (hgt : omegaTrue < omega) :
    pllStep m k omegaTrue omegaTrue = m * omegaTrue ∧
    pllStep m k omega omegaTrue - m * omegaTrue = (m - k) * (omega - omegaTrue) ∧
    0 ≤ pllStep m k omega omegaTrue - m * omegaTrue ∧
    pllStep m k omega omegaTrue - m * omegaTrue < m * (omega - omegaTrue) := by
  have hfac : pllStep m k omega omegaTrue - m * omegaTrue = (m - k) * (omega - omegaTrue) := by
    unfold pllStep
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  refine ⟨?_, hfac, ?_, ?_⟩
  · unfold pllStep
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
    omega
  · rw [hfac]
    exact Int.mul_nonneg (by omega) (by omega)
  · rw [hfac]
    have hpos : 0 < k * (omega - omegaTrue) := Int.mul_pos hkpos (by omega)
    have hdiff : m * (omega - omegaTrue) - (m - k) * (omega - omegaTrue) = k * (omega - omegaTrue) := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.neg_add, Int.neg_neg]
      omega
    omega

def isPrimeNat (n : Nat) : Bool :=
  2 ≤ n && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)

/-- Theorem 4 (Mod-12 Prime Spoke Confinement): across 5 <= n <= 240, every prime lies strictly
    on the 4 coprime spokes {1, 5, 7, 11} mod 12 (equivalently {+1, -1, +5, -5}), disjoint from
    both even and mod-3 channels. -/
theorem mod12_counter_rotating_shells_isolate_primes :
    ((List.range 236).all (fun i =>
      let n := i + 5
      if isPrimeNat n then
        (n % 12 == 1 || n % 12 == 5 || n % 12 == 7 || n % 12 == 11) &&
        (n % 2 != 0) && (n % 3 != 0)
      else true)) = true := by
  rw [List.all_eq_true]
  intro i hi
  have hlt := List.mem_range.mp hi
  have hPrimeMod : ∀ n : Nat, 5 ≤ n → (n % 2 ≠ 0) → (n % 3 ≠ 0) →
      (n % 12 == 1 || n % 12 == 5 || n % 12 == 7 || n % 12 == 11) = true := by
    intro n _ h2 h3
    have : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
    rcases this with h | h | h | h <;> simp [h]
  by_cases hp : isPrimeNat (i + 5) = true
  · simp only [hp, ite_true]
    have hnotdvd : ∀ d : Nat, 2 ≤ d → d < i + 5 → (i + 5) % d ≠ 0 := by
      intro d hd1 hd2
      have hAll := (Bool.and_eq_true _ _).mp hp |>.2
      have hmem : d - 2 ∈ List.range (i + 5 - 2) := List.mem_range.mpr (by omega)
      have hv := (List.all_eq_true.mp hAll) (d - 2) hmem
      have hdeq : d - 2 + 2 = d := by omega
      rw [hdeq] at hv
      simpa using hv
    have h2 : (i + 5) % 2 ≠ 0 := hnotdvd 2 (by omega) (by omega)
    have h3 : (i + 5) % 3 ≠ 0 := hnotdvd 3 (by omega) (by omega)
    rw [hPrimeMod (i + 5) (by omega) h2 h3]
    simp only [Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨h2, h3⟩
  · simp [hp]

structure Quat4 where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def qConj (q : Quat4) : Quat4 :=
  { w := q.w, x := -q.x, y := -q.y, z := -q.z }

def qScale (s : Int) (q : Quat4) : Quat4 :=
  { w := s * q.w, x := s * q.x, y := s * q.y, z := s * q.z }

def qNormSq (q : Quat4) : Int :=
  q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

def qMul (a b : Quat4) : Quat4 :=
  { w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
    x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
    y := a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
    z := a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w }

private theorem qMul_assoc (a b c : Quat4) :
    qMul (qMul a b) c = qMul a (qMul b c) := by
  cases a; cases b; cases c
  simp only [qMul, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qConj_mul_self (c : Quat4) :
    qMul (qConj c) c = { w := qNormSq c, x := 0, y := 0, z := 0 } := by
  cases c
  simp only [qMul, qConj, qNormSq, Quat4.mk.injEq, Int.sub_eq_add_neg,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact ⟨trivial, by omega, by omega, by omega⟩

private theorem qMul_scalar_left (s : Int) (x : Quat4) :
    qMul { w := s, x := 0, y := 0, z := 0 } x = qScale s x := by
  cases x
  simp [qMul, qScale]

private theorem qMul_qScale_right (a : Quat4) (s : Int) (b : Quat4) :
    qMul a (qScale s b) = qScale s (qMul a b) := by
  cases a; cases b
  simp only [qMul, qScale, Quat4.mk.injEq, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

private theorem qScale_qScale (s1 s2 : Int) (x : Quat4) :
    qScale s1 (qScale s2 x) = qScale (s1 * s2) x := by
  cases x
  simp only [qScale, Quat4.mk.injEq, Int.mul_assoc]

private theorem qConj_qMul_cancel (c x : Quat4) :
    qMul (qConj c) (qMul c x) = qScale (qNormSq c) x := by
  rw [← qMul_assoc, qConj_mul_self, qMul_scalar_left]

/-- Theorem 5 (Telescoping Cycle-Close Nucleus Reversible Unbinding): promoting resolved cycles
    via non-commutative SU(2)/GHRR binding N_t = C_t * N_{t-1} preserves exact provenance back to
    Episode 0 via ordered conjugate unbinding conj(C_1) * conj(C_2) * N_2 = (||C_1||^2 ||C_2||^2) N_0. -/
theorem telescoping_nucleus_reversible_unbinding_to_origin (n0 c1 c2 : Quat4) :
    let n1 := qMul c1 n0
    let n2 := qMul c2 n1
    qMul (qConj c1) (qMul (qConj c2) n2) = qScale (qNormSq c1 * qNormSq c2) n0 := by
  dsimp only
  rw [qConj_qMul_cancel, qMul_qScale_right, qConj_qMul_cancel, qScale_qScale, Int.mul_comm]

end QCPF.VernierPLLAndTelescopingNucleus
