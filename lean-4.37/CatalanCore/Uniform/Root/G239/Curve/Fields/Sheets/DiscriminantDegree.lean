module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.InfinityReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial CatalanMeasure.Parametric
open AlgebraicData

theorem delta_degree_fifteen {P : Parameters} (d : AlgebraicData P)
    (h : OrdinaryLocalNode d.infinityPolynomial (-beta P) 0) :
    d.deltaPolynomial.natDegree ≤ 15 := by
  let R := Polynomial.reflect 17 d.deltaPolynomial
  let K : ℂ[X] := (1 - X) ^ 6 * (1 + X)
  have he : infinityDiscriminant d = K * R := infinityDiscriminant_reflect d
  have hK : K.eval 0 = 1 := by simp [K]
  obtain ⟨h0, h1⟩ := infinityDiscriminant_double d h
  rw [he] at h0 h1
  have hR0 : R.eval 0 = 0 := by simpa only [Polynomial.eval_mul, hK, one_mul] using h0
  rw [Polynomial.derivative_mul] at h1
  have hR1 : R.derivative.eval 0 = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, hR0, hK, mul_zero, zero_add, one_mul] using h1
  have hc0 : R.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hR0
  have hc1 : R.coeff 1 = 0 := by
    have hh : R.derivative.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hR1
    simpa only [Polynomial.coeff_derivative, Nat.zero_add, Nat.cast_zero, zero_add, Nat.cast_one, mul_one, one_mul] using hh
  have h17 : d.deltaPolynomial.coeff 17 = 0 := by
    simpa only [R, Polynomial.coeff_reflect, Polynomial.revAt_le (by norm_num : 0 ≤ 17), Nat.sub_zero] using hc0
  have h16 : d.deltaPolynomial.coeff 16 = 0 := by
    simpa only [R, Polynomial.coeff_reflect, Polynomial.revAt_le (by norm_num : 1 ≤ 17),
      show 17 - 1 = (16 : ℕ) by norm_num] using hc1
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hbig : 17 < n
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((delta_degree_seventeen d).trans_lt hbig)
  · have heq : n = 16 ∨ n = 17 := by omega
    rcases heq with rfl | rfl
    · exact h16
    · exact h17

#print axioms delta_degree_fifteen

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
