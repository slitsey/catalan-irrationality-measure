module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.PoleProduct

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set CoverAux Polynomial

noncomputable def canceledDenominator (d : Data) : Polynomial ℝ :=
  simplePolePolynomial d*(X-C 1)*(X-C d.e)

/-- The fully canceled differential of Cover's actual phase. Its rational
numerator and denominator are fixed by polynomial functions of the datum. -/
theorem cover_phase_canceled (d : Data) (h : d.Admissible) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀v∈upper,Complex.exp (Θ v)=d.phaseExp v)
    {v : ℂ} (hv : v∈upper) :
    2*CoverAux.eval (canceledDenominator d) (d.z v)*reducedY d v*deriv Θ v=
      CoverAux.eval (canceledCritical d) (d.z v)*Primitive.projectionDerivative d.η v := by
  have hden : CoverAux.eval d.E (d.z v)=
      CoverAux.eval (poleCancellation d) (d.z v)*CoverAux.eval (canceledDenominator d) (d.z v) := by
    have he := congrArg (fun p : Polynomial ℝ=>CoverAux.eval p (d.z v)) (canceled_denominator_identity d)
    simpa only [CoverAux.eval_mul,canceledDenominator] using he
  have hnum : CoverAux.eval (poleCancellation d) (d.z v)*CoverAux.eval (canceledCritical d) (d.z v)=
      CoverAux.eval (reducedCritical d) (d.z v) := by
    have he := congrArg (fun p : Polynomial ℝ=>CoverAux.eval p (d.z v)) (canceledCritical_identity d h)
    simpa only [CoverAux.eval_mul] using he
  have hE : CoverAux.eval d.E (d.z v)≠0 := by
    rw [←d.piValue_sq v]
    exact pow_ne_zero 2 (d.piValue_ne_zero h.η_pos hv)
  have hG : CoverAux.eval (poleCancellation d) (d.z v)≠0 := by
    rw [hden] at hE
    exact left_ne_zero_of_mul hE
  have he := cover_phase_cancel_H d h hΘ hexp hv
  rw [hden,←hnum] at he
  apply mul_left_cancel₀ hG
  linear_combination he

 theorem canceledDenominator_ne_zero (d : Data) (h : d.Admissible) {v : ℂ} (hv : v∈upper) :
    CoverAux.eval (canceledDenominator d) (d.z v)≠0 := by
  have hE : CoverAux.eval d.E (d.z v)≠0 := by
    rw [←d.piValue_sq v]
    exact pow_ne_zero 2 (d.piValue_ne_zero h.η_pos hv)
  have he := congrArg (fun p : Polynomial ℝ=>CoverAux.eval p (d.z v)) (canceled_denominator_identity d)
  simp only [CoverAux.eval_mul] at he
  rw [he] at hE
  simpa only [canceledDenominator,CoverAux.eval_mul] using right_ne_zero_of_mul hE

#print axioms cover_phase_canceled
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
