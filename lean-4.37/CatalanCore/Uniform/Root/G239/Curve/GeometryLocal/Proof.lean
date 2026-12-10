module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Ordinary
public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Marked
public import CatalanCore.Uniform.Root.G239.Curve.FamilyGeometrySigns

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open AlgebraicData CatalanMeasure.Parametric

theorem family_local_geometry_proof (t : NodeParameter) : FamilyLocalGeometry (familyData t) := by
  refine {
    real_ordinary := family_real_ordinary t
    complex_ordinary := family_complex_ordinary t
    local_zero := ?_
    local_one := ?_
    local_minus_one := minus_one_local_branch (familyData t) (familyGeometrySign048 t)
    regular_minus_one := minus_one_regular (familyData t) (familyGeometrySign048 t) (familyGeometrySign049 t)
    local_infinity := ?_
  }
  · simpa only [Complex.ofReal_neg] using zero_local_node (familyData t) (ne_of_gt (familyGeometrySign045 t))
  · simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using
      one_local_branch (familyData t) (ne_of_lt (familyGeometrySign047 t))
  · simpa only [Complex.ofReal_neg] using infinity_local_node (familyData t) (ne_of_lt (familyGeometrySign046 t))

#print axioms family_local_geometry_proof

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
