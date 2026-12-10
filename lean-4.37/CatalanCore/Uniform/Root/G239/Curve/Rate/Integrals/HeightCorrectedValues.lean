module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootContinuity
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def heightCorrectedValue (active : Bool) (input : RootInput)
    (t : NodeParameter) (s : ℝ) : ℂ :=
  inputFunction input.approximation s-inputFunction input.inverse s*
    heightPathRootTaylor active input (familyData t) s 0

theorem heightCorrectedValue_continuous (active : Bool) (input : RootInput) (t : NodeParameter) :
    Continuous (heightCorrectedValue active input t) :=
  (inputFunction_continuous input.approximation).sub
    ((inputFunction_continuous input.inverse).mul
      (heightPathRootTaylor_continuous active input (familyData t) 0))

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
