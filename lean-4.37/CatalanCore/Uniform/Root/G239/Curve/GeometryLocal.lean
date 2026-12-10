module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Defs
public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Proof
public import CatalanCore.Uniform.Root.G239.Curve.GeometryEnds
public import CatalanCore.Uniform.Root.G239.Curve.BranchExhaustion
public import CatalanCore.Uniform.Root.G239.Curve.RealNodeUnique
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData

theorem family_local_geometry (t : NodeParameter) : FamilyLocalGeometry (familyData t) := by
  exact GeometryLocalProof.family_local_geometry_proof t

#print axioms family_local_geometry
end CatalanCore.Uniform.Root.G239.Curve
