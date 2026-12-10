module

public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
public import CatalanCore.Uniform.Root.G239.Curve.GeometryRegular
public import CatalanCore.Uniform.Decay.Machine.RH.Curve
public import CatalanCore.Uniform.Root.G239.Measure

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanMeasure.Parametric CatalanCore.Uniform CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.RH Polynomial

theorem familyData_regular (t : NodeParameter) : ∃ e : Ends, QuarticRegular (familyData t) e := by
  exact ⟨geometryEnds t,family_geometry_regular t⟩

noncomputable def familyEnds (t : NodeParameter) : Ends :=
  Classical.choose (familyData_regular t)
theorem familyEnds_regular (t : NodeParameter) : QuarticRegular (familyData t) (familyEnds t) :=
  Classical.choose_spec (familyData_regular t)

#print axioms familyData_regular
#print axioms exists_node_family
#print axioms familyData_nodes
#print axioms familyData_im

end CatalanCore.Uniform.Root.G239.Curve
