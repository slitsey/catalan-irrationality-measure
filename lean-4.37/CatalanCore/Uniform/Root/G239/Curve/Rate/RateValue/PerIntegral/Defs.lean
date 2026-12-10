module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.AllUnits
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.Coefficients
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.MarkedEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.WeightedRate
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.CertifiedRate

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory

noncomputable def rateCentreLower (i : Fin 9) : ℝ :=
  ((rateUnitThresholds i).centreIntegral.1:ℝ)/(rateUnitThresholds i).integralDenominator
noncomputable def rateCentreUpper (i : Fin 9) : ℝ :=
  ((rateUnitThresholds i).centreIntegral.2:ℝ)/(rateUnitThresholds i).integralDenominator
noncomputable def rateDirectionLower (i : Fin 9) : ℝ :=
  ((rateUnitThresholds i).mainIntegral.1:ℝ)/(rateUnitThresholds i).integralDenominator
noncomputable def rateDirectionUpper (i : Fin 9) : ℝ :=
  ((rateUnitThresholds i).mainIntegral.2:ℝ)/(rateUnitThresholds i).integralDenominator
noncomputable def rateIntegralError (i : Fin 9) : ℝ :=
  ((![3,2,7,7,2,3,6,131,301] : Fin 9 → ℝ) i)/1000000000000

noncomputable def rateUnitEstimate (i : Fin 9) : ℝ :=
  let bs := rateUnitThresholds i
  let r := 2*Continuation.thresholdSum bs.residual
  let correction := Continuation.thresholdSum bs.inverseDefect*r+
    Continuation.thresholdSum bs.quadratic*r^2+
    Continuation.thresholdSum bs.cubic*r^3+
    Continuation.thresholdSum bs.quartic*r^4
  ((5/4:ℝ)*ratePathPower i/(4:ℝ)^(ratePathPower i-1))*
    (Continuation.thresholdSum (bs.residual.drop 2)+correction)+1/1000000000000

structure RatePathRoot (t : NodeParameter) (i : Fin 9) where
  value : ℝ → ℂ
  continuous : ContinuousOn value (Icc (0:ℝ) 1)
  close : ∀ s∈Icc (0:ℝ) 1,
    ‖value s-CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.inputFunction (rateUnitInput i) s‖≤1/1000
  physical : ∀ s∈Ioo (0:ℝ) 1,
    (familyData t).G
      (Source.physicalReference (ratePathSheet i)
        (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)+
        (s:ℂ)^(2*ratePathPower i)*value s)
      (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)=0

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

