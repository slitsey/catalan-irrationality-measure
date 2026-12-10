module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.RootProperties
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.ResidualMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.RootCorrection
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def rateCorrectionError (i : Fin 9) : ℝ :=
  let bs := rateUnitThresholds i
  let r := 2*thresholdSum bs.residual
  thresholdSum bs.inverseDefect*r+thresholdSum bs.quadratic*r^2+
    thresholdSum bs.cubic*r^3+thresholdSum bs.quartic*r^4

theorem RatePathRoot.first_correction_error {t : NodeParameter} {i : Fin 9}
    (R : RatePathRoot t i) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖R.value s-inputFunction (rateUnitInput i) s+rateResidualCurve i (rateFamilyCoordinates t) s‖ ≤
      rateCorrectionError i := by
  obtain ⟨hδ,hroot⟩ := R.correction_properties s hs
  have h := family_rate_scaled_bounds t (ratePathSheet i) (rateUnitAnchor i) rateUnitHeight
    (ratePathAnchor i) (5/4) (rateUnitAnchor_realizes i)
    (by simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using rateUnitHeight_realizes)
    (ratePathPower i) (rateUnitInput i) (rateUnitInverse i)
    (rateUnit_bits i).1 (rateUnit_bits i).2 (rateUnitThresholds i) (rateUnit_checked i) s hs
  rw [rateResidualCurve_family]
  exact quartic_first_correction_error _ _ _ _ _ _ _ _ _ _ _ _ hroot
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hδ

#print axioms RatePathRoot.first_correction_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
