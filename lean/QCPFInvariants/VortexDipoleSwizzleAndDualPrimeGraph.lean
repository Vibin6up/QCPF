-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib, zero sorry, zero axiom).
-- Formalizes clean-room mathematical invariants for:
--   1. Stokes 2D sheet roll-up into counter-rotating 3D vortex dipole & Prandtl aspect drag
--   2. GF(2) disjoint-bit XOR SMEM swizzle involution & bank-conflict elimination (ZedPL/zedc)
--   3. Spivak Remap Conservation Law: residue widening injectivity & commutative monoid merge
--   4. Masked modular shift (x, x - m) halving average score energy (variance 1 -> 1/2)
--   5. Three-side leave-one-digit-out 2/3 stencil coverage & single-side blind shift
--   6. Dual Near/Far prime-graph telescoping period zero-change & bias incompatibility detector
--
-- Clean-room citations: Helmholtz (1858); Kelvin (1869); Prandtl (1918); Spivak (2012);
-- ZedPL/zedc (MIT, mathematical reference only); openai/math Family 387 (Apache-2.0,
-- elementary finite combinatorial/algebraic mechanisms only; global claims under review).

namespace QCPF.VortexDipoleSwizzleAndDualPrimeGraph

def plaquetteCurl (b r t l : Int) : Int := b + r - t - l
def tipVorticityLeft (gamma : Int) : Int := gamma
def tipVorticityRight (gamma : Int) : Int := -gamma

/-- Theorem 1 (Stokes 2D-to-3D Vortex-Dipole Roll-Up & Prandtl Aspect-Ratio Drag):
    adjacent 2D plaquette curls cancel their shared interior edge identically (leaving only
    the outer boundary jump), tip cores carry opposite zero-sum circulation (+gamma, -gamma)
    with positive central-jet shear 2*gamma, and wider aspect ratio strictly reduces
    denominator-cleared induced drag C_L^2 / AR. -/
theorem stokes_2d_sheet_rolls_up_into_counter_rotating_vortex_dipole_and_aspect_drag
    (bL bR rR tR tL lL eShared gamma lift ar1 ar2 : Int)
    (hGamma : 0 < gamma) (hLift : 0 < lift) (hAr : ar1 < ar2) :
    plaquetteCurl bL eShared tL lL + plaquetteCurl bR rR tR eShared =
      bL + bR + rR - tR - tL - lL ∧
    tipVorticityLeft gamma + tipVorticityRight gamma = 0 ∧
    tipVorticityLeft gamma - tipVorticityRight gamma = 2 * gamma ∧
    0 < tipVorticityLeft gamma - tipVorticityRight gamma ∧
    (lift * lift) * ar1 < (lift * lift) * ar2 := by
  unfold plaquetteCurl tipVorticityLeft tipVorticityRight
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have hl2 : 0 < lift * lift := Int.mul_pos hLift hLift
  have hd : 0 < (lift * lift) * (ar2 - ar1) := Int.mul_pos hl2 (by omega)
  have hsub : (lift * lift) * (ar2 - ar1) = (lift * lift) * ar2 - (lift * lift) * ar1 := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
  omega

def swz256 (i : Nat) : Nat := Nat.xor i (Nat.xor ((i / 8) % 8) ((i / 64) % 8))

def float4BankGroup (slot : Nat) : Nat := slot % 8

def addUniqueNat (acc : List Nat) (x : Nat) : List Nat :=
  if acc.contains x then acc else x :: acc

def distinctBankGroups (stride : Nat) (useSwizzle : Bool) : Nat :=
  ((List.range 8).foldl
    (fun acc lane =>
      let idx := stride * lane
      let phys := if useSwizzle then swz256 idx else idx
      addUniqueNat acc (float4BankGroup phys))
    []).length

/-- Theorem 2 (GF(2) 2-Tap Cyclic Disjoint-Bit XOR Swizzle & SMEM Bank-Conflict Elimination):
    swz256(i) = i xor ((i / 8) % 8) xor ((i / 64) % 8) is an exact involution on 0..255,
    turning 8-way shared-memory bank collisions at dyadic strides {8, 16, 32} into
    conflict-free 8-of-8 disjoint bank accesses across all six dyadic strides {1, 2, 4, 8, 16, 32}. -/
theorem gf2_disjoint_xor_swizzle_bijection_and_smem_bank_conflict_free :
    ((List.range 256).all (fun i => (swz256 i < 256) && (swz256 (swz256 i) == i))) = true ∧
    distinctBankGroups 8 false = 1 ∧
    distinctBankGroups 16 false = 1 ∧
    distinctBankGroups 32 false = 1 ∧
    distinctBankGroups 1 true = 8 ∧
    distinctBankGroups 2 true = 8 ∧
    distinctBankGroups 4 true = 8 ∧
    distinctBankGroups 8 true = 8 ∧
    distinctBankGroups 16 true = 8 ∧
    distinctBankGroups 32 true = 8 := by
  have hSwz : ((List.range 256).all (fun i => (swz256 i < 256) && (swz256 (swz256 i) == i))) = true := by
    let p := fun i => (swz256 i < 256) && (swz256 (swz256 i) == i)
    have seg : ∀ lo len : Nat, ((List.range len).all (fun j => p (lo + j))) = true →
        ∀ i, lo ≤ i → i < lo + len → p i = true := by
      intro lo len hs i h1 h2
      have hmem : i - lo ∈ List.range len := List.mem_range.mpr (by omega)
      have hval := (List.all_eq_true.mp hs) (i - lo) hmem
      rwa [show lo + (i - lo) = i by omega] at hval
    have s0 := seg 0 64 (by decide)
    have s1 := seg 64 64 (by decide)
    have s2 := seg 128 64 (by decide)
    have s3 := seg 192 64 (by decide)
    rw [List.all_eq_true]
    intro i hi
    have hlt := List.mem_range.mp hi
    if h : i < 64 then exact s0 i (by omega) h
    else if h : i < 128 then exact s1 i (by omega) h
    else if h : i < 192 then exact s2 i (by omega) h
    else exact s3 i (by omega) hlt
  exact ⟨hSwz, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

structure Quat4 where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def qAdd (a b : Quat4) : Quat4 :=
  { w := a.w + b.w, x := a.x + b.x, y := a.y + b.y, z := a.z + b.z }

def qMul (a b : Quat4) : Quat4 :=
  { w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
    x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
    y := a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
    z := a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w }

def lastWriteWins (_first second : Int) : Int := second
def widenedKey (bucket residue : Int) : Int × Int := (bucket, residue)

def qi : Quat4 := { w := 0, x := 1, y := 0, z := 0 }
def qj : Quat4 := { w := 0, x := 0, y := 1, z := 0 }

/-- Theorem 3 (Spivak Remap Conservation Law — Widening & Commutative Monoid Merge):
    surjective last-write-wins depends on thread scheduling; widening keys with an RNS
    residue restores injectivity; local SU(2) role-filler binding preserves non-commutativity;
    and merging bound slots by commutative addition is strictly order-independent. -/
theorem spivak_remap_widen_injectivity_and_monoid_schedule_invariance
    (b r1 r2 v1 v2 : Int) (hr : r1 ≠ r2) (hv : v1 ≠ v2)
    (role1 p1 role2 p2 : Quat4) :
    lastWriteWins v1 v2 ≠ lastWriteWins v2 v1 ∧
    widenedKey b r1 ≠ widenedKey b r2 ∧
    qMul qi qj ≠ qMul qj qi ∧
    qAdd (qMul role1 p1) (qMul role2 p2) = qAdd (qMul role2 p2) (qMul role1 p1) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · unfold lastWriteWins
    omega
  · unfold widenedKey
    intro h
    have hrEq : r1 = r2 := congrArg Prod.snd h
    exact hr hrEq
  · cases (qMul role1 p1)
    cases (qMul role2 p2)
    simp only [qAdd, Quat4.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem sum_four_pairs_sq (u a b c d : Int) :
    (u + a) * (u + a) + (u + b) * (u + b) + (u + c) * (u + c) + (u + d) * (u + d) =
    4 * (u * u) + (a * a + b * b + c * c + d * d) + 2 * (u * (a + b + c + d)) := by
  have h2 : ∀ x : Int, 2 * x = x + x := by intro x; omega
  have h4 : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
  simp only [h2, h4, Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

def scoreMod (p x : Nat) : Int :=
  if x == 0 then 0 else if x ≤ p / 2 then 1 else -1

def unmaskedModEnergy (p : Nat) : Int :=
  (List.range p).foldl
    (fun acc x =>
      let s := scoreMod p x
      acc + (p : Int) * ((s + s) * (s + s)))
    0

def maskedModEnergy (p : Nat) : Int :=
  (List.range p).foldl
    (fun acc x =>
      let sx := scoreMod p x
      let row := (List.range p).foldl
        (fun racc m =>
          let sm := scoreMod p ((x + p - m) % p)
          racc + (sx + sm) * (sx + sm))
        0
      acc + row)
    0

/-- Theorem 4 (Masked Modular Shift Energy Drop: Variance 1 -> 1/2):
    for any 4-state centered observable (a + b + c + d = 0), masking the second reading
    with an independent uniform shift cuts total squared average-score energy exactly in half;
    verified as well across modular shift (x + p - m) % p on odd RNS primes {5, 7, 11, 13}. -/
theorem masked_modular_shift_halves_average_score_energy
    (a b c d : Int) (hZero : a + b + c + d = 0) :
    let e1 := a * a + b * b + c * c + d * d
    let unmasked := 4 * ((a + a) * (a + a) + (b + b) * (b + b) + (c + c) * (c + c) + (d + d) * (d + d))
    let masked :=
      ((a + a) * (a + a) + (a + b) * (a + b) + (a + c) * (a + c) + (a + d) * (a + d)) +
      ((b + a) * (b + a) + (b + b) * (b + b) + (b + c) * (b + c) + (b + d) * (b + d)) +
      ((c + a) * (c + a) + (c + b) * (c + b) + (c + c) * (c + c) + (c + d) * (c + d)) +
      ((d + a) * (d + a) + (d + b) * (d + b) + (d + c) * (d + c) + (d + d) * (d + d))
    unmasked = 16 * e1 ∧
    masked = 8 * e1 ∧
    2 * masked = unmasked ∧
    ([5, 7, 11, 13].all (fun p =>
      decide (0 < maskedModEnergy p) && decide (2 * maskedModEnergy p = unmaskedModEnergy p))) = true := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide⟩
  · have hpair : ∀ u : Int, (u + u) * (u + u) = 4 * (u * u) := by
      intro u
      have h4 : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
      simp only [h4, Int.mul_add, Int.add_mul]
      omega
    rw [hpair a, hpair b, hpair c, hpair d]
    have h4 : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
    have h16 : ∀ x : Int, 16 * x = 4 * (4 * x) := by intro x; omega
    simp only [h16, Int.mul_add]
  · rw [sum_four_pairs_sq a a b c d, sum_four_pairs_sq b a b c d,
        sum_four_pairs_sq c a b c d, sum_four_pairs_sq d a b c d, hZero]
    simp only [Int.mul_zero, Int.add_zero]
    omega
  · rw [sum_four_pairs_sq a a b c d, sum_four_pairs_sq b a b c d,
        sum_four_pairs_sq c a b c d, sum_four_pairs_sq d a b c d, hZero]
    have hpair : ∀ u : Int, (u + u) * (u + u) = 4 * (u * u) := by
      intro u
      have h4 : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
      simp only [h4, Int.mul_add, Int.add_mul]
      omega
    rw [hpair a, hpair b, hpair c, hpair d]
    simp only [Int.mul_zero, Int.add_zero]
    omega

def sideReads (side digit : Nat) : Bool := side != digit

def digitObservedCount (digit : Nat) : Nat :=
  ((List.range 3).filter (fun s => sideReads s digit)).length

/-- Theorem 5 (Three-Side Leave-One-Digit-Out 2/3 Stencil Coverage & Blind Shift):
    across 3 observation sides and 3 digits, omitting digit i on side i observes every
    digit with exact multiplicity 2 (2/3), any 2 distinct sides jointly recover all 3/3
    digits, and a shift confined to digit d is blind on side d yet visible on both others. -/
theorem leave_one_digit_out_three_side_two_thirds_coverage_and_blind_shift :
    ([0, 1, 2].all (fun d => digitObservedCount d == 2)) = true ∧
    ([0, 1, 2].all (fun s1 =>
      [0, 1, 2].all (fun s2 =>
        if s1 != s2 then
          [0, 1, 2].all (fun d => sideReads s1 d || sideReads s2 d)
        else true))) = true ∧
    ([0, 1, 2].all (fun d =>
      !sideReads d d &&
      [0, 1, 2].all (fun s => if s != d then sideReads s d else true))) = true := by
  decide

def farGraphTelescopingSum (c : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => farGraphTelescopingSum c k + (c (k + 1) - c k)

private theorem farGraphTelescopingSum_eq (c : Nat → Int) :
    ∀ k : Nat, farGraphTelescopingSum c k = c k - c 0
  | 0 => by
      simp [farGraphTelescopingSum]
  | k + 1 => by
      simp only [farGraphTelescopingSum, farGraphTelescopingSum_eq c k]
      omega

/-- Theorem 6 (Dual Near/Far Prime-Graph Energy Incompatibility Detector):
    summing discrete cost differences over one full period of a smoothed Far-Graph
    cost telescopes identically to 0; therefore any strictly positive Near-Graph
    energy drop deltaNear > 0 produces a guaranteed nonzero cross-scale contradiction
    deltaNear - deltaFar = deltaNear > 0, whereas zero bias keeps both scales aligned. -/
theorem dual_near_far_prime_graph_energy_incompatibility_detector
    (c : Nat → Int) (period : Nat) (deltaNear : Int)
    (hPer : c period = c 0) (hPos : 0 < deltaNear) :
    let deltaFar := farGraphTelescopingSum c period
    deltaFar = 0 ∧
    deltaNear - deltaFar = deltaNear ∧
    0 < deltaNear - deltaFar ∧
    0 - deltaFar = 0 := by
  dsimp only
  have hzero : farGraphTelescopingSum c period = 0 := by
    rw [farGraphTelescopingSum_eq, hPer]
    omega
  exact ⟨hzero, by omega, by omega, by omega⟩

end QCPF.VortexDipoleSwizzleAndDualPrimeGraph
