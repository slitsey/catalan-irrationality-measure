module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralEstimate

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory Arithmetic

 theorem rate_unit_estimate_le_error_interior (i : Fin 9) (hi : i.val<5) :
    rateUnitEstimate i≤rateIntegralError i := by
  fin_cases i <;> first | omega | norm_num [rateUnitEstimate,rateIntegralError,rateUnitThresholds,
    Continuation.thresholdSum,ratePathPower,Representative.thresholds,M2.thresholds,
    H0.thresholds,H1.thresholds,H2.thresholds,Z2.thresholds,Z3.thresholds,
    O2.thresholds,O3.thresholds]

 theorem rate_path_integral_bounds_interior (t : NodeParameter) (i : Fin 9) (hi : i.val<5)
    (R : RatePathRoot t i) :
    |(∫ s in (0:ℝ)..1, (physicalWeight (5/4) (ratePathPower i) s*R.value s).re)-
      rateCentreApprox i-affineFamilyParameter t*rateFirstApprox i|≤rateIntegralError i :=
  (rate_path_integral_estimate t i R).trans (rate_unit_estimate_le_error_interior i hi)

 theorem rate_integral_error_sum :
    (∑ i, |rateIntegralWeight i| * rateIntegralError i)≤(1/10000000:ℝ) := by
  norm_num [Fin.sum_univ_succ,rateIntegralWeight,rateIntegralError]

#print axioms rate_path_integral_bounds_interior
#print axioms rate_unit_estimate_le_error_interior
#print axioms rate_integral_error_sum
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
