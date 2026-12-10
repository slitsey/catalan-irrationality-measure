module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve

theorem unitScale_node : (unitScale:ℤ)=nodeListScale := by rfl

theorem unitCentre_node : unitCentre=nodeListCentre := by rfl

theorem familyDelta_node : (familyDelta:ℤ)=nodeListDelta := by rfl

theorem unitScale_pos : 0<unitScale := by
  have hh := nodeScale_pos
  rw [← unitScale_node] at hh
  exact_mod_cast hh

theorem familyDelta_pos : 0<familyDelta := by
  have hh := nodeDelta_pos
  rw [← familyDelta_node] at hh
  exact_mod_cast hh

#print axioms familyDelta_node
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
