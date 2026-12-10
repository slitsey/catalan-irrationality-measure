module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.DiscriminantScaling

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Polynomial CatalanMeasure.Parametric
open AlgebraicData

noncomputable def infinityCoefficients {P : Parameters} (d : AlgebraicData P) : Fin 5 → ℂ[X] := ![
  C (d.C0 : ℂ) * X ^ 3 + C (d.v 3 : ℂ) * X ^ 2 + C (d.C2 : ℂ) * X,
  -(C ((B0 P : ℝ) : ℂ) * X ^ 4 + C (d.B1 : ℂ) * X ^ 3 + C (d.v 1 : ℂ) * X ^ 2 +
    C (d.v 2 : ℂ) * X + C ((B4 P : ℝ) : ℂ)),
  (1 - X) * (C ((A0 P : ℝ) : ℂ) * X ^ 3 + C (d.A1 : ℂ) * X ^ 2 + C (d.v 0 : ℂ) * X + C ((A3 P : ℝ) : ℂ)),
  -(C ((a2 P - b2 P : ℝ) : ℂ) * (1 - X) ^ 2 * (1 + X) -
    C ((2 * a3 P + b1 P : ℝ) : ℂ) * (1 - X) ^ 3 * (1 + X)),
  (1 - X) ^ 3 * (1 + X)]

noncomputable def infinityDiscriminant {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  quarticDiscriminant (infinityCoefficients d 4) (infinityCoefficients d 3)
    (infinityCoefficients d 2) (infinityCoefficients d 1) (infinityCoefficients d 0)

noncomputable def infinitySlice {P : Parameters} (d : AlgebraicData P) (r : ℂ) : ℂ[X] :=
  ∑ i : Fin 5, infinityCoefficients d i * C (r ^ (i : ℕ))

theorem infinitySlice_eval {P : Parameters} (d : AlgebraicData P) (r u : ℂ) :
    (infinitySlice d r).eval u = (d.infinityPolynomial u).eval r := by
  simp only [infinitySlice, infinityCoefficients, AlgebraicData.infinityPolynomial,
    Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_neg]
  norm_num
  ring

theorem infinitySlice_derivative {P : Parameters} (d : AlgebraicData P) (r u : ℂ) :
    (infinitySlice d r).derivative.eval u = deriv (fun t => (d.infinityPolynomial t).eval r) u := by
  have he : (fun t => (d.infinityPolynomial t).eval r) = fun t => (infinitySlice d r).eval t := by
    funext t
    exact (infinitySlice_eval d r t).symm
  rw [he, Polynomial.deriv]

theorem infinity_slice_quartic {P : Parameters} (d : AlgebraicData P) (r u : ℂ) :
    (d.infinityPolynomial u).eval r =
      (infinityCoefficients d 4).eval u * r ^ 4 + (infinityCoefficients d 3).eval u * r ^ 3 +
      (infinityCoefficients d 2).eval u * r ^ 2 + (infinityCoefficients d 1).eval u * r +
      (infinityCoefficients d 0).eval u := by
  rw [← infinitySlice_eval]
  simp only [infinitySlice, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  norm_num
  ring

theorem infinity_derivative_quartic {P : Parameters} (d : AlgebraicData P) (r u : ℂ) :
    (d.infinityPolynomial u).derivative.eval r =
      4 * (infinityCoefficients d 4).eval u * r ^ 3 +
      3 * (infinityCoefficients d 3).eval u * r ^ 2 +
      2 * (infinityCoefficients d 2).eval u * r + (infinityCoefficients d 1).eval u := by
  simp only [infinityCoefficients, AlgebraicData.infinityPolynomial, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_neg]
  norm_num
  ring

theorem infinity_parameter_quartic {P : Parameters} (d : AlgebraicData P) (r u : ℂ) :
    deriv (fun t => (d.infinityPolynomial t).eval r) u =
      (infinityCoefficients d 4).derivative.eval u * r ^ 4 +
      (infinityCoefficients d 3).derivative.eval u * r ^ 3 +
      (infinityCoefficients d 2).derivative.eval u * r ^ 2 +
      (infinityCoefficients d 1).derivative.eval u * r + (infinityCoefficients d 0).derivative.eval u := by
  rw [← infinitySlice_derivative]
  simp only [infinitySlice, Polynomial.derivative_sum, Polynomial.derivative_mul,
    Polynomial.derivative_C, mul_zero, add_zero, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  norm_num <;>
    simp only [Polynomial.derivative_pow, Polynomial.derivative_C, zero_mul, mul_zero,
      Polynomial.eval_zero, add_zero] <;> ring

theorem infinityDiscriminant_double {P : Parameters} (d : AlgebraicData P)
    (h : OrdinaryLocalNode d.infinityPolynomial (-beta P) 0) :
    (infinityDiscriminant d).eval 0 = 0 ∧ (infinityDiscriminant d).derivative.eval 0 = 0 := by
  have h0 := h.1
  have h1 := h.2.1
  have ht := h.2.2.1
  rw [infinity_slice_quartic] at h0
  rw [infinity_derivative_quartic] at h1
  rw [infinity_parameter_quartic] at ht
  constructor
  · simpa only [infinityDiscriminant, quarticDiscriminant, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat] using
      quarticDiscriminant_zero_of_double _ _ _ _ _ (-beta P : ℂ) h0 h1
  · exact discriminant_derivative_at_node _ _ _ _ _ 0 (-beta P) h0 h1 ht

#print axioms infinityDiscriminant_double

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
