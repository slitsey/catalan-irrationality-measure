module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.RuntimeSound
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.HelpCompile
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.HelpSpecialize

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

 theorem preparedCircuit_specialized_value {n : ℕ} (xd : Fin n → ℚ) (p : List (Term n))
    (t₀ h : ℚ) (B : ℕ) (Y : List (ℤ × ℤ)) (τ : ℝ) :
    (preparedCircuit (specializePolynomial xd p) (parameterNumerator t₀ h)
      (coefficientCircuit Y) (parameterDenominator t₀ h) (2^B)).value (τ : ℂ) =
      polyVal p (fun k => (xd k : ℝ)) ((t₀ : ℝ)+(h : ℝ)*τ)
        ((inputCircuit B Y).value (τ : ℂ)) := by
  have hcomp := compileNumerator_specialized_value (specializePolynomial xd p)
    (parameterNumerator t₀ h) (coefficientCircuit Y) (parameterDenominator t₀ h) (2^B)
    (τ : ℂ) (parameterDenominator_positive t₀ h) (by positivity)
    (specializePolynomial_degrees xd p)
  have ht : (parameterNumerator t₀ h).evaluate GaussianInt.toComplex (τ : ℂ) /
        (parameterDenominator t₀ h : ℂ) = (((t₀ : ℝ)+(h : ℝ)*τ : ℝ) : ℂ) := by
    rw [parameterCircuit_value]
    push_cast
    rfl
  rw [ht] at hcomp
  exact hcomp.trans (specializePolynomial_value xd p _ _)

 theorem preparedCircuit_specialized_positive {n : ℕ} (xd : Fin n → ℚ) (p : List (Term n))
    (t₀ h : ℚ) (B : ℕ) (Y : List (ℤ × ℤ)) :
    0 < (preparedCircuit (specializePolynomial xd p) (parameterNumerator t₀ h)
      (coefficientCircuit Y) (parameterDenominator t₀ h) (2^B)).scale := by
  exact preparedCircuit_positive _ _ _ _ _ (specializePolynomial_positive xd p)
    (parameterDenominator_positive t₀ h) (by positivity)

end CatalanCore.Uniform.Decay.Machine.Fast.Packing
