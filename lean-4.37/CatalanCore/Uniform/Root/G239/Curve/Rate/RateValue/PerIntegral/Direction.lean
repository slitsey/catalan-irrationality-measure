module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.WeightedBox

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Arithmetic

 theorem rate_direction_sum_bounds (d : Fin 9 → ℝ)
    (hd : ∀ i, rateDirectionLower i≤d i ∧ d i≤rateDirectionUpper i) :
    |∑ i, rateIntegralWeight i*d i|≤2221347/1000000000000 := by
  have h := weighted_box_bounds rateIntegralWeight d rateDirectionLower rateDirectionUpper hd
  norm_num [Fin.sum_univ_succ,rateIntegralWeight,rateDirectionLower,rateDirectionUpper,
    rateUnitThresholds,Representative.thresholds,M2.thresholds,H0.thresholds,H1.thresholds,H2.thresholds,
    Z2.thresholds,Z3.thresholds,O2.thresholds,O3.thresholds] at h ⊢
  apply abs_le.mpr
  constructor <;> linarith [h.1,h.2]

#print axioms rate_direction_sum_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
