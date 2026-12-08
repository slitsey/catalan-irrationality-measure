module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.PolynomialDifferential
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals Set

/-- The automatic radical derivative is the evaluator's existing y derivative. -/
theorem radical_code_value {n : ℕ} (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) :
    (PolynomialCode.radical (PolynomialCode.ofTerms p)).value x t y = polyVal (derivY p) x t y := by
  have hh := PolynomialCode.hasDerivAt_radical (PolynomialCode.ofTerms p) x t y
  have hh' : HasDerivAt (polyVal p x t)
      ((PolynomialCode.radical (PolynomialCode.ofTerms p)).value x t y) y := by
    simpa only [PolynomialCode.ofTerms_value] using hh
  exact hh'.unique (hasDerivAt_polyVal p x t y)

theorem derivative_den_value {n : ℕ} (A : CurveIntegral n) (k : Fin n) (C s : ℚ)
    (x : Fin n → ℝ) (t : ℝ) (y : ℂ) :
    polyVal (parameterDerivative A k C s).den x t y =
      polyVal A.den x t y ^ 2 * polyVal (derivY A.P) x t y := by
  simp only [parameterDerivative, Expression.compile_value, Expression.value, Expression.value_pow,
    PolynomialCode.ofTerms_value, radical_code_value]

/-- Parameter differentiation leaves the marked branch unchanged, since its new denominator
only adds the already nonzero P_y factor. -/
theorem parameterDerivative_isBranch {n : ℕ} (A : CurveIntegral n) (k : Fin n) (C s : ℚ)
    {x : Fin n → ℝ} {y : ℝ → ℂ} (hy : A.IsBranch x y) :
    (parameterDerivative A k C s).IsBranch x y := by
  refine ⟨hy.1,?_,hy.2.2⟩
  intro t ht
  have hh := hy.2.1 t ht
  refine ⟨hh.1,hh.2.1,?_⟩
  rw [derivative_den_value]
  apply mul_ne_zero (pow_ne_zero 2 hh.2.2)
  rw [← (hasDerivAt_polyVal A.P x t (y t)).deriv]
  exact hh.2.1

/-- The exact algebraic formula used by the derived integral descriptor. -/
theorem derivative_integrand_formula {n : ℕ} (A : CurveIntegral n) (k : Fin n) (C s : ℚ)
    (x : Fin n → ℝ) (Y : ℝ → ℂ) (t : ℝ) :
    (parameterDerivative A k C s).integrand x Y t =
      let P := PolynomialCode.ofTerms A.P
      let N := PolynomialCode.ofTerms A.num
      let D := PolynomialCode.ofTerms A.den
      (((PolynomialCode.parameter k N).value x t (Y t) * D.value x t (Y t) -
          N.value x t (Y t) * (PolynomialCode.parameter k D).value x t (Y t)) *
          (PolynomialCode.radical P).value x t (Y t) -
        ((PolynomialCode.radical N).value x t (Y t) * D.value x t (Y t) -
          N.value x t (Y t) * (PolynomialCode.radical D).value x t (Y t)) *
          (PolynomialCode.parameter k P).value x t (Y t)) /
        (D.value x t (Y t)^2 * (PolynomialCode.radical P).value x t (Y t)) := by
  simp only [CurveIntegral.integrand, parameterDerivative, Expression.compile_value,
    Expression.value_sub, Expression.value, Expression.value_pow]

#print axioms parameterDerivative_isBranch
#print axioms derivative_integrand_formula

end CatalanCore.Uniform.Decay.Machine.SolveAux
