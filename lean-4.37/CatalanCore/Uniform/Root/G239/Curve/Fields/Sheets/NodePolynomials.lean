module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Division
public import CatalanCore.Uniform.Root.G239.Curve.Quartic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open AlgebraicData

noncomputable def leadingCoefficient (z : ℂ) : ℂ := z ^ 3 * (z - 1) ^ 3 * (z + 1)
noncomputable def cubicCoefficient (P : Parameters) (z : ℂ) : ℂ :=
  -(((a2 P - b2 P : ℝ) : ℂ) * z ^ 3 * (z - 1) ^ 2 * (z + 1) -
    ((2 * a3 P + b1 P : ℝ) : ℂ) * z ^ 2 * (z - 1) ^ 3 * (z + 1))
noncomputable def quadraticCoefficient {P : Parameters} (d : AlgebraicData P) (z : ℂ) : ℂ :=
  z * (z - 1) * d.N2 z

noncomputable def GyAsTPolynomial {P : Parameters} (d : AlgebraicData P) (y : ℂ) : ℂ[X] :=
  C (4 * y ^ 3) * (X ^ 3 * (X - 1) ^ 3 * (X + 1)) -
    C (3 * y ^ 2) * (C ((a2 P - b2 P : ℝ) : ℂ) * X ^ 3 * (X - 1) ^ 2 * (X + 1) -
      C ((2 * a3 P + b1 P : ℝ) : ℂ) * X ^ 2 * (X - 1) ^ 3 * (X + 1)) +
    C (2 * y) * (X * (X - 1) * d.N2Polynomial) - d.N3Polynomial

theorem GyAsTPolynomial_eval {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    (GyAsTPolynomial d y).eval z = d.Gy y z := by
  rw [Gy_formula]
  simp only [GyAsTPolynomial, N2Polynomial, N3Polynomial, N2, N3, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  ring

theorem Gyt_polynomial {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    d.Gyt y z = (GyAsTPolynomial d y).derivative.eval z := by
  change deriv (fun t => d.Gy y t) z = _
  have he : (fun t => d.Gy y t) = fun t => (GyAsTPolynomial d y).eval t := by
    funext t
    exact (GyAsTPolynomial_eval d y t).symm
  rw [he]
  exact Polynomial.deriv _

theorem Gtt_polynomial {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    d.Gtt y z = (d.GAsTPolynomial y).derivative.derivative.eval z := by
  change deriv (fun t => d.Gt y t) z = _
  have he : (fun t => d.Gt y t) = fun t => (d.GAsTPolynomial y).derivative.eval t := by
    funext t
    exact Gt_polynomial d y t
  rw [he]
  exact Polynomial.deriv _

theorem Gyy_formula {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    d.Gyy y z = 12 * leadingCoefficient z * y ^ 2 +
      6 * cubicCoefficient P z * y + 2 * quadraticCoefficient d z := by
  simp only [Gyy, GPolynomial, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_C_mul, Polynomial.derivative_C, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero, leadingCoefficient, cubicCoefficient, quadraticCoefficient]
  norm_num
  ring

theorem quartic_y_expansion {P : Parameters} (d : AlgebraicData P) (y z u : ℂ) :
    d.G (y + u) z = d.G y z + d.Gy y z * u +
      (6 * leadingCoefficient z * y ^ 2 + 3 * cubicCoefficient P z * y + quadraticCoefficient d z) * u ^ 2 +
      (4 * leadingCoefficient z * y + cubicCoefficient P z) * u ^ 3 + leadingCoefficient z * u ^ 4 := by
  rw [Gy_formula]
  simp only [G, GPolynomial, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, leadingCoefficient,
    cubicCoefficient, quadraticCoefficient]
  ring

#print axioms quartic_y_expansion
#print axioms Gyy_formula

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
