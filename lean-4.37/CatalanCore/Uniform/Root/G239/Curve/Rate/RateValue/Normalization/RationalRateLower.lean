module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.WeightedRate
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH

def rateLogarithmLower : ℚ := 6322*(6931471803/10000000000)+(55007/2)*(16094379123/10000000000)

theorem rate_logarithm_lower : (rateLogarithmLower:ℝ)≤6322*Real.log 2+55007/2*Real.log 5 := by
  have h2:=Real.log_two_gt_d9
  have h5:=Real.log_five_gt_d9
  norm_num [rateLogarithmLower] at h2 h5 ⊢
  linarith

theorem rate_lower_from_weighted_integral_bound (C : Curve CatalanCore.GNV.g239)
    (J : Fin 9 → ℝ) (K : ℝ)
    (hr : C.rate=6322*Real.log 2+55007/2*Real.log 5+
      116*(-232*J 0+232*J 1-211*J 2-253*J 3-464*J 4-315*J 5-280*J 6+15*J 7+27*J 8))
    (hK : K≤∑ i,rateIntegralWeight i*J i)
    (hmargin : (6519.75127:ℝ)*4^2≤rateLogarithmLower+116*K) :
    (6519.75127:ℝ)*4^2≤C.rate := by
  have hl:=rate_logarithm_lower
  rw [hr,←rate_integral_linear_combination]
  linarith

#print axioms rate_logarithm_lower
#print axioms rate_lower_from_weighted_integral_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
