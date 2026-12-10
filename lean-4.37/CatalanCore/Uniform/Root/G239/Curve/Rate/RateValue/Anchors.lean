module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyEndpoint

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

 theorem family_left_row_anchor (t : NodeParameter) :
    (-2:ℝ) ∈ (familyEnds t).interval 1 :=
  CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.family_left_anchor t

 theorem family_column_anchor (t : NodeParameter) :
    (1/2:ℝ) ∈ (familyEnds t).interval 4 :=
  CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.family_positive_endpoint t

 theorem family_cb_le_half (t : NodeParameter) : (familyEnds t).cb≤(1/2:ℝ) :=
  CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.family_cb_le_half t

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
