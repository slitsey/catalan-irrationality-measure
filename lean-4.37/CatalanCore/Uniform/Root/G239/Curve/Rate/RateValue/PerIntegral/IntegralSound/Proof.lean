module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.PointwiseError
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.AffineIntegral
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory Continuation

theorem rate_path_integral_estimate_proof (t : NodeParameter) (i : Fin 9) (R : RatePathRoot t i) :
    |(∫ s in (0:ℝ)..1, (physicalWeight (5/4) (ratePathPower i) s*R.value s).re)-
      rateCentreApprox i-affineFamilyParameter t*rateFirstApprox i| ≤ rateUnitEstimate i := by
  have he := affine_integral_error
    (fun s => (physicalWeight (5/4) (ratePathPower i) s*R.value s).re)
    (fun s => (rateCentreCurve i s).re) (fun s => (rateDirectionCurve i s).re)
    (affineFamilyParameter t) _
    (Complex.continuous_re.comp_continuousOn
      ((physicalWeight_continuous (5/4) (ratePathPower i)).continuousOn.mul R.continuous))
    (Complex.continuous_re.comp (rateCentreCurve_continuous i))
    (Complex.continuous_re.comp (rateDirectionCurve_continuous i))
    (fun s hs => R.pointwise_integral_error s hs)
  obtain ⟨hC,hD⟩ := rate_polynomial_integral_bounds i
  exact rate_affine_integral_midpoint i _ _ _ _ _ (affineFamilyParameter_bound t) he hC hD

#print axioms rate_path_integral_estimate_proof
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
