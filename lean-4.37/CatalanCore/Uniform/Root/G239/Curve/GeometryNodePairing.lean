module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.Proof
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
/-- certified cubic-path identification. -/
theorem family_node_pairing (t : NodeParameter) : NodeInfinityPairing (familyData t) := by
  exact NodePairing.node_pairing t
#print axioms family_node_pairing
end CatalanCore.Uniform.Root.G239.Curve
