module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PathValues
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WeightedAffine
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set
open CatalanCore.Uniform.Decay.Machine.RH

def rateIntegralWeight : Fin 9 → ℝ := ![-232,232,-211,-253,-464,-315,-280,15,27]

theorem rate_integral_linear_combination (J : Fin 9 → ℝ) :
    ∑ i,rateIntegralWeight i*J i=
      -232*J 0+232*J 1-211*J 2-253*J 3-464*J 4-315*J 5-280*J 6+15*J 7+27*J 8 := by
  simp [Fin.sum_univ_succ,rateIntegralWeight]
  ring

theorem rate_lower_of_affine_integrals (C : Curve CatalanCore.GNV.g239)
    (J c d e : Fin 9 → ℝ) (σ : ℝ)
    (hσ : |σ|≤1/2) (he : ∀ i,|J i-c i-σ*d i|≤e i)
    (hr : C.rate=6322*Real.log 2+55007/2*Real.log 5+
      116*(-232*J 0+232*J 1-211*J 2-253*J 3-464*J 4-315*J 5-280*J 6+15*J 7+27*J 8)) :
    6322*Real.log 2+55007/2*Real.log 5+
      116*((∑ i,rateIntegralWeight i*c i)-(1/2:ℝ)*|∑ i,rateIntegralWeight i*d i|-
        (∑ i,|rateIntegralWeight i| * e i))≤C.rate := by
  have hh:=weighted_affine_lower rateIntegralWeight J c d e σ (1/2) hσ he
  rw [hr,←rate_integral_linear_combination]
  linarith

#print axioms rate_lower_of_affine_integrals
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

