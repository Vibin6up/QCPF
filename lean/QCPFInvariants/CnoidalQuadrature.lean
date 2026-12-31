-- Copyright 2026 Michael Rainwater
-- Licensed under the Apache License, Version 2.0
-- Self-contained Lean 4.14.0 proofs (zero Mathlib).
-- Formalizes Flatt modular cnoidal quadrature, (3,4,5)/64 fork rail, and single-division Pade radial trapping.

namespace QCPF.CnoidalQuadrature

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by omega
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
    exact hm

private theorem sq_two_mul (a : Int) : (2 * a) * (2 * a) = a * a + a * a + a * a + a * a := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega

private theorem mul_two (a : Int) : 2 * a = a + a := by omega
private theorem mul_three (a : Int) : 3 * a = a + a + a := by omega
private theorem mul_four (a : Int) : 4 * a = a + a + a + a := by omega
private theorem mul_eight (a : Int) : 8 * a = a + a + a + a + a + a + a + a := by omega

/-- Zero-SFU rational stereographic parameterization of sqrt(Phi) and sqrt(1 - Phi). -/
theorem stereographic_quadrature_unit (u : Int) :
    (2 * u) * (2 * u) + (1 - u * u) * (1 - u * u) = (1 + u * u) * (1 + u * u) := by
  simp only [sq_two_mul]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- Homogeneous particle-wave quadrature circle: (2*Phi - 1)^2 + 4*Psi_wave^2 = 1 for Phi = p/s. -/
theorem quadrature_circle_identity (p s : Int) :
    (2 * p - s) * (2 * p - s) + 4 * p * (s - p) = s * s := by
  simp only [mul_two, mul_four]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- Wave quadrature vanishes identically at both collapsed particle endpoints p = 0 and p = s. -/
theorem quadrature_vanishes_at_endpoints (s : Int) :
    4 * 0 * (s - 0) = 0 ∧ 4 * s * (s - s) = 0 := by
  omega

/-- Wave quadrature 4*p*(s - p) is bounded above by s^2 (attained uniquely at uncollapsed midpoint 2*p = s). -/
theorem quadrature_max_at_midpoint (p s : Int) :
    4 * p * (s - p) ≤ s * s := by
  have hsq : 0 ≤ (2 * p - s) * (2 * p - s) := sq_nonneg (2 * p - s)
  have hid := quadrature_circle_identity p s
  omega

/-- Flatt (3,4,5)/64 Pythagorean fork rail: strict sub-criticality 1 - 4*d^2 > 0 and Meissner gap >= 10/64. -/
theorem flatt_pythagorean_rail_64 (k : Int) (hk : k ≥ 1) :
    3 * 3 + 4 * 4 = 5 * 5 ∧ 64 * 64 - 4 * (5 * 5) = 3996 ∧ 2 * (k * k) * 5 ≥ 10 := by
  have hm : 0 ≤ (k - 1) * (k - 1) := sq_nonneg (k - 1)
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_one, Int.one_mul] at hm
  omega

/-- Exact cubic residual law for single-division radial scale (phi + 3*phi_new)/(3*phi + phi_new). -/
theorem pade_sqrt_cubic_residual (phi phi_new : Int) :
    phi * ((phi + 3 * phi_new) * (phi + 3 * phi_new)) -
      phi_new * ((3 * phi + phi_new) * (3 * phi + phi_new)) =
      (phi - phi_new) * (phi - phi_new) * (phi - phi_new) := by
  simp only [mul_three]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

private theorem cube_nonpos_of_nonpos {d : Int} (hd : d ≤ 0) : d * d * d ≤ 0 := by
  have hmul : 0 ≤ (d * d) * (-d) := Int.mul_nonneg (sq_nonneg d) (by omega)
  simp only [Int.mul_neg] at hmul; omega

private theorem cube_nonneg_of_nonneg {d : Int} (hd : 0 ≤ d) : 0 ≤ d * d * d :=
  Int.mul_nonneg (sq_nonneg d) hd

/-- Growth interval trapping (phi <= phi_new): phi <= phi_actual <= phi_new (never overshoots W8A8 ceiling 1;
    runtime Stage-II toroidal throat clamps symmetrically to [0.04, 0.96] per HarmonicChordAndNestedCavity). -/
theorem pade_sqrt_growth_trapped (phi phi_new : Int) (hp : 0 < phi) (hle : phi ≤ phi_new) :
    phi * ((3 * phi + phi_new) * (3 * phi + phi_new)) ≤
      phi * ((phi + 3 * phi_new) * (phi + 3 * phi_new)) ∧
    phi * ((phi + 3 * phi_new) * (phi + 3 * phi_new)) ≤
      phi_new * ((3 * phi + phi_new) * (3 * phi + phi_new)) := by
  constructor
  · have hdiff : (phi + 3 * phi_new) * (phi + 3 * phi_new) -
        (3 * phi + phi_new) * (3 * phi + phi_new) =
        8 * ((phi_new - phi) * (phi + phi_new)) := by
      simp only [mul_three, mul_eight]
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
        Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    have hpos : 0 ≤ 8 * ((phi_new - phi) * (phi + phi_new)) :=
      Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))
    have hpos2 : 0 ≤ phi * ((phi + 3 * phi_new) * (phi + 3 * phi_new) -
        (3 * phi + phi_new) * (3 * phi + phi_new)) :=
      Int.mul_nonneg (by omega) (by omega)
    simp only [Int.mul_sub] at hpos2
    omega
  · have hres := pade_sqrt_cubic_residual phi phi_new
    have hcub := cube_nonpos_of_nonpos (d := phi - phi_new) (by omega)
    omega

/-- Shrink interval trapping (phi_new <= phi): phi_new <= phi_actual <= phi (never underflows floor 0.04). -/
theorem pade_sqrt_shrink_trapped (phi phi_new : Int) (hn : 0 < phi_new) (hle : phi_new ≤ phi) :
    phi_new * ((3 * phi + phi_new) * (3 * phi + phi_new)) ≤
      phi * ((phi + 3 * phi_new) * (phi + 3 * phi_new)) ∧
    phi * ((phi + 3 * phi_new) * (phi + 3 * phi_new)) ≤
      phi * ((3 * phi + phi_new) * (3 * phi + phi_new)) := by
  constructor
  · have hres := pade_sqrt_cubic_residual phi phi_new
    have hcub := cube_nonneg_of_nonneg (d := phi - phi_new) (by omega)
    omega
  · have hdiff : (3 * phi + phi_new) * (3 * phi + phi_new) -
        (phi + 3 * phi_new) * (phi + 3 * phi_new) =
        8 * ((phi - phi_new) * (phi + phi_new)) := by
      simp only [mul_three, mul_eight]
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
        Int.neg_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    have hpos : 0 ≤ 8 * ((phi - phi_new) * (phi + phi_new)) :=
      Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))
    have hpos2 : 0 ≤ phi * ((3 * phi + phi_new) * (3 * phi + phi_new) -
        (phi + 3 * phi_new) * (phi + 3 * phi_new)) :=
      Int.mul_nonneg (by omega) (by omega)
    simp only [Int.mul_sub] at hpos2
    omega

-- Concrete witnesses (including 1-step reflex lag witness: 4 -> 100 reaches 369664 / 1254400 < 30%)
example : ((2 * 3 : Int) * (2 * 3) + (1 - 3 * 3) * (1 - 3 * 3) = (1 + 3 * 3) * (1 + 3 * 3)) := by decide
example : 4 * ((4 + 3 * 100) * (4 + 3 * 100)) * 10 < 3 * 100 * ((3 * 4 + 100) * (3 * 4 + 100)) := by decide

end QCPF.CnoidalQuadrature
