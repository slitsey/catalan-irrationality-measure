module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
public import CatalanCore.Uniform.Root.G239.Curve.LocalPolynomials
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData
structure FamilyLocalGeometry (d : AlgebraicData CatalanCore.GNV.g239) : Prop where
  real_ordinary : d.Gyy d.ya d.ca ≠ 0 ∧
    0 < (d.Gyy d.ya d.ca*d.Gtt d.ya d.ca-(d.Gyt d.ya d.ca)^2).re
  complex_ordinary : d.Gyy d.yw d.w ≠ 0 ∧
    d.Gyy d.yw d.w*d.Gtt d.yw d.w-(d.Gyt d.yw d.w)^2 ≠ 0
  local_zero : OrdinaryLocalNode d.zeroPolynomial (-a3 CatalanCore.GNV.g239) 0
  local_one : SimpleLocalBranch d.onePolynomial (a2 CatalanCore.GNV.g239/2) 1
  local_minus_one : SimpleLocalBranch d.reciprocalPolynomial 0 (-1)
  regular_minus_one : (d.GPolynomial (-1)).natDegree = 2 ∧ (d.GPolynomial (-1)).Separable
  local_infinity : OrdinaryLocalNode d.infinityPolynomial (-beta CatalanCore.GNV.g239) 0

end CatalanCore.Uniform.Root.G239.Curve
