module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.RationalRateLower
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.RepresentativeData
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.M2Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Z2Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Z3Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.O2Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.O3Data
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH

def rateThresholds : Fin 9 → Arithmetic.Thresholds :=
  ![Arithmetic.Representative.thresholds,Arithmetic.M2.thresholds,Arithmetic.H0.thresholds,
    Arithmetic.H1.thresholds,Arithmetic.H2.thresholds,Arithmetic.Z2.thresholds,Arithmetic.Z3.thresholds,
    Arithmetic.O2.thresholds,Arithmetic.O3.thresholds]

noncomputable def rateCentreApprox (i : Fin 9) : ℝ :=
  ((rateThresholds i).centreIntegral.1+(rateThresholds i).centreIntegral.2:ℤ)/(2*((rateThresholds i).integralDenominator:ℝ))

noncomputable def rateFirstApprox (i : Fin 9) : ℝ :=
  ((rateThresholds i).mainIntegral.1+(rateThresholds i).mainIntegral.2:ℤ)/(2*((rateThresholds i).integralDenominator:ℝ))

theorem rate_midpoint_margin : (6519.75127:ℝ)*4^2≤rateLogarithmLower+
    116*((∑ i,rateIntegralWeight i*rateCentreApprox i)-(1/2:ℝ)*|∑ i,rateIntegralWeight i*rateFirstApprox i|-
      (1/10000000:ℝ)) := by
  norm_num [rateLogarithmLower,rateCentreApprox,rateFirstApprox,rateThresholds,rateIntegralWeight,
    Fin.sum_univ_succ,Arithmetic.Representative.thresholds,Arithmetic.M2.thresholds,
    Arithmetic.H0.thresholds,Arithmetic.H1.thresholds,Arithmetic.H2.thresholds,
    Arithmetic.Z2.thresholds,Arithmetic.Z3.thresholds,Arithmetic.O2.thresholds,Arithmetic.O3.thresholds]

theorem rate_from_certified_midpoints (C : Curve CatalanCore.GNV.g239)
    (J e : Fin 9 → ℝ) (σ : ℝ) (hσ : |σ|≤1/2)
    (he : ∀ i,|J i-rateCentreApprox i-σ*rateFirstApprox i|≤e i)
    (hE : (∑ i,|rateIntegralWeight i| * e i)≤(1/10000000:ℝ))
    (hr : C.rate=6322*Real.log 2+55007/2*Real.log 5+
      116*(-232*J 0+232*J 1-211*J 2-253*J 3-464*J 4-315*J 5-280*J 6+15*J 7+27*J 8)) :
    (6519.75127:ℝ)*4^2≤C.rate := by
  apply rate_lower_from_weighted_integral_bound C J
    ((∑ i,rateIntegralWeight i*rateCentreApprox i)-(1/2:ℝ)*|∑ i,rateIntegralWeight i*rateFirstApprox i|-
      (1/10000000:ℝ)) hr
  · have hh:=weighted_affine_lower rateIntegralWeight J rateCentreApprox rateFirstApprox e σ (1/2) hσ he
    linarith
  · exact rate_midpoint_margin

#print axioms rate_midpoint_margin
#print axioms rate_from_certified_midpoints
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
