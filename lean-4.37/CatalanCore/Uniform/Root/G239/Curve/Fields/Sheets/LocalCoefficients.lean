module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.QuarticFamily
public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantPolynomial

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Polynomial CatalanMeasure.Parametric
open AlgebraicData

noncomputable def physicalCoefficients {P : Parameters} (d : AlgebraicData P) : Fin 5 → ℂ[X] := ![
  d.N4Polynomial, -d.N3Polynomial, X * (X - 1) * d.N2Polynomial,
  -(C ((a2 P - b2 P : ℝ) : ℂ) * X ^ 3 * (X - 1) ^ 2 * (X + 1) -
    C ((2 * a3 P + b1 P : ℝ) : ℂ) * X ^ 2 * (X - 1) ^ 3 * (X + 1)),
  X ^ 3 * (X - 1) ^ 3 * (X + 1)]

noncomputable def zeroCoefficients {P : Parameters} (d : AlgebraicData P) : Fin 5 → ℂ[X] := ![
  X * d.N4Polynomial, -d.N3Polynomial, (X - 1) * d.N2Polynomial,
  -(C ((a2 P - b2 P : ℝ) : ℂ) * X * (X - 1) ^ 2 * (X + 1) -
    C ((2 * a3 P + b1 P : ℝ) : ℂ) * (X - 1) ^ 3 * (X + 1)),
  (X - 1) ^ 3 * (X + 1)]

noncomputable def oneCoefficients {P : Parameters} (d : AlgebraicData P) : Fin 5 → ℂ[X] := ![
  (X - 1) * d.N4Polynomial, -d.N3Polynomial, X * d.N2Polynomial,
  -(C ((a2 P - b2 P : ℝ) : ℂ) * X ^ 3 * (X + 1) -
    C ((2 * a3 P + b1 P : ℝ) : ℂ) * X ^ 2 * (X - 1) * (X + 1)),
  X ^ 3 * (X + 1)]

theorem physicalFamily_eq {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    quarticFamily (physicalCoefficients d) z = d.GPolynomial z := by
  simp [quarticFamily, physicalCoefficients, GPolynomial, N2Polynomial, N3Polynomial,
    N4Polynomial, N2, N3, N4]
  <;> ring

theorem zeroFamily_eq {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    quarticFamily (zeroCoefficients d) z = d.zeroPolynomial z := by
  simp [quarticFamily, zeroCoefficients, zeroPolynomial, N2Polynomial, N3Polynomial,
    N4Polynomial, N2, N3, N4]
  <;> ring

theorem oneFamily_eq {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    quarticFamily (oneCoefficients d) z = d.onePolynomial z := by
  simp [quarticFamily, oneCoefficients, onePolynomial, N2Polynomial, N3Polynomial,
    N4Polynomial, N2, N3, N4]
  <;> ring

theorem reducedDiscriminant_comm {R : Type*} [CommRing R] (t u v B c d e : R) :
    reducedDiscriminant t u v B c d e = reducedDiscriminant u t v B c d e := by
  unfold reducedDiscriminant
  ring

theorem discriminant_residue {R : Type*} [CommRing R] (t u v B c d e : R) :
    quarticDiscriminant (u ^ 3 * v) (-(u ^ 2 * v * B)) (u * c) (-d) (t * e) =
      u ^ 6 * v * reducedDiscriminant t u v B c d e := by
  have hh := quarticDiscriminant_scaled (1 : R) u v B c d (t * e)
  simp only [one_pow, one_mul, neg_one_mul, neg_mul] at hh
  rw [hh]
  congr 1
  unfold reducedDiscriminant
  ring

#print axioms physicalFamily_eq
#print axioms discriminant_residue

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
