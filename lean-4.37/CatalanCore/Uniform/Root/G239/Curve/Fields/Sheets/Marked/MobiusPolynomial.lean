module
public import CatalanCore.Uniform.Root.G239.Curve.RealRootRank
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric

noncomputable def mobiusPolynomial {P : Parameters} (d : AlgebraicData P) (z : ℂ) : ℂ[X] :=
  C (d.G Complex.I z)*X^4+
  C (-4*Complex.I*(d.GPolynomial z).coeff 4-3*(d.GPolynomial z).coeff 3+
    2*Complex.I*(d.GPolynomial z).coeff 2+(d.GPolynomial z).coeff 1)*X^3+
  C (-6*(d.GPolynomial z).coeff 4+3*Complex.I*(d.GPolynomial z).coeff 3+(d.GPolynomial z).coeff 2)*X^2+
  C (4*Complex.I*(d.GPolynomial z).coeff 4+(d.GPolynomial z).coeff 3)*X+C ((d.GPolynomial z).coeff 4)

theorem quartic_eval_by_coefficients {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    d.G y z=(d.GPolynomial z).coeff 4*y^4+(d.GPolynomial z).coeff 3*y^3+
      (d.GPolynomial z).coeff 2*y^2+(d.GPolynomial z).coeff 1*y+(d.GPolynomial z).coeff 0 := by
  have hd := RealRootRankCore.quartic_degree_le d z
  have he := Polynomial.eval_eq_sum_range' (p := d.GPolynomial z) (by omega : (d.GPolynomial z).natDegree < 5) y
  change (d.GPolynomial z).eval y=_
  rw [he]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
  ring

theorem mobius_polynomial_rescaling {P : Parameters} (d : AlgebraicData P) (z w : ℂ) (hw : w ≠ 0) :
    (mobiusPolynomial d z).eval w=w^4*d.G (Complex.I+w⁻¹) z := by
  simp only [mobiusPolynomial,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  rw [quartic_eval_by_coefficients d Complex.I z,quartic_eval_by_coefficients d (Complex.I+w⁻¹) z]
  field_simp [hw] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem mobius_coefficient_four {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    (mobiusPolynomial d z).coeff 4=d.G Complex.I z := by
  simp only [mobiusPolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

theorem mobius_degree_le {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    (mobiusPolynomial d z).natDegree ≤ 4 := by
  unfold mobiusPolynomial
  compute_degree

theorem mobius_coefficient_continuous {P : Parameters} (d : AlgebraicData P) (k : ℕ) :
    Continuous (fun z => (mobiusPolynomial d z).coeff k) := by
  have hG : Continuous (fun z : ℂ => d.G Complex.I z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hh := (RealRootRankCore.quartic_analytic d (z,Complex.I)).continuousAt.comp (f := fun t : ℂ => (t,Complex.I))
      (show ContinuousAt (fun t : ℂ => (t,Complex.I)) z by fun_prop)
    simpa only [Function.comp_def] using hh
  have h4 := RealRootRankCore.coefficient_continuous d 4
  have h3 := RealRootRankCore.coefficient_continuous d 3
  have h2 := RealRootRankCore.coefficient_continuous d 2
  have h1 := RealRootRankCore.coefficient_continuous d 1
  simp only [mobiusPolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  split_ifs <;> fun_prop

theorem mobius_degree_two_zero_double {P : Parameters} (d : AlgebraicData P) {z : ℂ}
    (hd : (d.GPolynomial z).natDegree=2) :
    (mobiusPolynomial d z).IsRoot 0 ∧ (mobiusPolynomial d z).derivative.IsRoot 0 ∧
      (mobiusPolynomial d z).derivative.derivative.eval 0 ≠ 0 := by
  have h4 : (d.GPolynomial z).coeff 4=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h3 : (d.GPolynomial z).coeff 3=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp : d.GPolynomial z ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  have h2 : (d.GPolynomial z).coeff 2 ≠ 0 := by rw [← hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp
  constructor
  · simp [mobiusPolynomial,Polynomial.IsRoot.def,h4]
  constructor
  · norm_num [mobiusPolynomial,Polynomial.IsRoot.def,derivative_add,derivative_C_mul,derivative_X_pow,derivative_X,derivative_C,h4,h3]
  · simpa [mobiusPolynomial,derivative_add,derivative_C_mul,derivative_X_pow,derivative_X,derivative_C,h4,h3] using
      mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) h2

#print axioms mobius_polynomial_rescaling
#print axioms mobius_degree_two_zero_double
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked