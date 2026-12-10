module

public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodeParameter_order : nodeParameterLo≤nodeParameterHi := by
  have hs : (0 : ℚ)≤(nodeListScale : ℚ) := by exact_mod_cast nodeScale_pos.le
  have hd : (0 : ℚ)≤(nodeListDelta : ℚ) := by exact_mod_cast nodeDelta_pos.le
  unfold nodeParameterLo nodeParameterHi
  apply div_le_div_of_nonneg_right _ hs
  push_cast
  linarith

noncomputable def nodeParameterLeft : NodeParameter :=
  ⟨nodeParameterLo,le_rfl,by exact_mod_cast nodeParameter_order⟩
noncomputable def nodeParameterRight : NodeParameter :=
  ⟨nodeParameterHi,by exact_mod_cast nodeParameter_order,le_rfl⟩

end CatalanCore.Uniform.Root.G239.Curve
