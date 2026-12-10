module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralEstimate
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.EndpointEstimate

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory

theorem rate_path_integral_bounds_endpoints (t : NodeParameter) (i : Fin 9) (hi : 5 ≤ i.val)
    (R : RatePathRoot t i) :
    |(∫ s in (0:ℝ)..1, (physicalWeight (5/4) (ratePathPower i) s*R.value s).re)-
      rateCentreApprox i-affineFamilyParameter t*rateFirstApprox i|≤rateIntegralError i := by
  exact (rate_path_integral_estimate t i R).trans (rate_unit_estimate_le_error_endpoints i hi)

#print axioms rate_path_integral_bounds_endpoints
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

