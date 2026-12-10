module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Discriminant
public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantPolynomial

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial CatalanMeasure.Parametric

theorem discriminant_scale {R : Type*} [CommRing R] (a b c d e s : R) :
    quarticDiscriminant (s * a) (s * b) (s * c) (s * d) (s * e) =
      s ^ 6 * quarticDiscriminant a b c d e := by
  unfold quarticDiscriminant
  ring

theorem discriminant_scale_variable {R : Type*} [CommRing R] (a b c d e s : R) :
    quarticDiscriminant (a * s ^ 4) (b * s ^ 3) (c * s ^ 2) (d * s) e =
      s ^ 12 * quarticDiscriminant a b c d e := by
  unfold quarticDiscriminant
  ring

theorem delta_degree_seventeen {P : Parameters} (d : AlgebraicData P) :
    d.deltaPolynomial.natDegree ≤ 17 := by
  unfold AlgebraicData.deltaPolynomial reducedDiscriminant
  unfold AlgebraicData.N2Polynomial AlgebraicData.N3Polynomial AlgebraicData.N4Polynomial
  compute_degree

#print axioms delta_degree_seventeen

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
