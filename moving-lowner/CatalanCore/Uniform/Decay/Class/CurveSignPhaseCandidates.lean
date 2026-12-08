module

public import CatalanCore.Uniform.Decay.Class.CurveSignData
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

/-- A zero on the marked characteristic lift must be a discriminant candidate. -/
theorem characteristic_zero_discriminant
    {N E : Polynomial ℂ} {z F Fz Pi : ℂ}
    (equation : (PhaseForm.characteristic N E).HoldsAt z F Fz Pi)
    (zero : F = 0) :
    (N ^ 2 - E).eval z = 0 := by
  have hN : N.eval z = Pi := by
    simpa only [zero, Complex.cosh_zero, one_mul] using equation.2.1
  rw [Polynomial.eval_sub, Polynomial.eval_pow, hN, equation.2.2, sub_self]

/-- The univariate zero candidate for an algebraic phase is the specialization
of its marked equation at phase zero. -/
theorem algebraic_zero_candidate
    {p : Polynomial (Polynomial ℂ)} {z F Fz Pi : ℂ}
    (equation : (PhaseForm.algebraic p).HoldsAt z F Fz Pi)
    (zero : F = 0) :
    (p.coeff 0).eval z = 0 := by
  have h : (p.map (Polynomial.evalRingHom z)).eval F = 0 := equation.2
  rw [zero, Polynomial.eval_zero_map, ← Polynomial.coeff_zero_eq_eval_zero] at h
  exact h

/-- On a regular projected chart, the critical points of the level differential
are precisely the zeros of its phase. The local-order checker handles the other charts. -/
theorem differential_zero_iff_phase_zero
    {F projectionDerivative : ℂ} (projectionRegular : projectionDerivative ≠ 0) :
    F * projectionDerivative = 0 ↔ F = 0 := by
  simp only [mul_eq_zero, projectionRegular, or_false]

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.characteristic_zero_discriminant
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.algebraic_zero_candidate

