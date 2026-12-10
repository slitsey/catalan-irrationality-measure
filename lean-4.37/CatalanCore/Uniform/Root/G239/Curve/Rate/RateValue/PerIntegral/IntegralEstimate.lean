module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.Proof

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory

/-- Shared semantic estimate; endpoint/interior wrappers use the same formula. -/
theorem rate_path_integral_estimate (t : NodeParameter) (i : Fin 9) (R : RatePathRoot t i) :
    |(∫ s in (0:ℝ)..1, (physicalWeight (5/4) (ratePathPower i) s*R.value s).re)-
      rateCentreApprox i-affineFamilyParameter t*rateFirstApprox i|≤rateUnitEstimate i := by
  exact rate_path_integral_estimate_proof t i R

#print axioms rate_path_integral_estimate
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
