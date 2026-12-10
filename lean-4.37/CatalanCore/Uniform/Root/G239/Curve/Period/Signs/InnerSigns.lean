module
public import CatalanCore.Uniform.Root.G239.Curve.Fields
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfProof
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.InnerDefs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
/-- inner period signs. -/
theorem family_period_inner_signs :
    (familyPrepared nodeParameterInnerLeft).period < 0 ∧
    0 < (familyPrepared nodeParameterInnerRight).period := by
  exact PeriodSigns.inner_signs
end CatalanCore.Uniform.Root.G239.Curve
