module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.NodeBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open AlgebraicData CatalanMeasure.Parametric

theorem family_real_ordinary (t : NodeParameter) :
    let d := familyData t
    d.Gyy d.ya d.ca ≠ 0 ∧ 0 < (d.Gyy d.ya d.ca*d.Gtt d.ya d.ca-(d.Gyt d.ya d.ca)^2).re := by
  let d := familyData t
  obtain ⟨hyy,hyt,htt⟩ := second_derivatives_real d d.ya d.ca
  exact real_hessian_positive_of_bounds (d.Gyy d.ya d.ca) (d.Gyt d.ya d.ca) (d.Gtt d.ya d.ca)
    hyy hyt htt (family_real_yy_bounds t) (family_real_yt_bounds t) (family_real_tt_bounds t)

theorem family_complex_ordinary (t : NodeParameter) :
    let d := familyData t
    d.Gyy d.yw d.w ≠ 0 ∧ d.Gyy d.yw d.w*d.Gtt d.yw d.w-(d.Gyt d.yw d.w)^2 ≠ 0 := by
  let d := familyData t
  exact complex_hessian_nonzero_of_bounds (d.Gyy d.yw d.w) (d.Gyt d.yw d.w) (d.Gtt d.yw d.w)
    (family_complex_yy_re_bounds t) (family_complex_yy_im_bounds t)
    (family_complex_yt_re_bounds t) (family_complex_yt_im_bounds t)
    (family_complex_tt_re_bounds t) (family_complex_tt_im_bounds t)

#print axioms family_real_ordinary
#print axioms family_complex_ordinary

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
