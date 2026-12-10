module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.Defs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Arithmetic

theorem rate_unit_estimate_le_error_endpoints (i : Fin 9) (hi : 5 ≤ i.val) :
    rateUnitEstimate i ≤ rateIntegralError i := by
  fin_cases i
  all_goals norm_num at hi
  all_goals norm_num [rateUnitEstimate,rateIntegralError,rateUnitThresholds,
    Continuation.thresholdSum,ratePathPower,Representative.thresholds,M2.thresholds,
    H0.thresholds,H1.thresholds,H2.thresholds,Z2.thresholds,Z3.thresholds,O2.thresholds,O3.thresholds]

#print axioms rate_unit_estimate_le_error_endpoints
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
