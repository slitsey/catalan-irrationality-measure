module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.LocalCoefficients

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Polynomial CatalanMeasure.Parametric
open AlgebraicData

noncomputable def parameterCubic (P : Parameters) : ℂ[X] :=
  C ((a2 P - b2 P : ℝ) : ℂ) * X - C ((2 * a3 P + b1 P : ℝ) : ℂ) * (X - 1)

theorem physicalDiscriminant_factor {P : Parameters} (d : AlgebraicData P) :
    familyDiscriminant (physicalCoefficients d) =
      X ^ 6 * (X - 1) ^ 6 * (X + 1) * d.deltaPolynomial := by
  dsimp only [familyDiscriminant, physicalCoefficients]
  change quarticDiscriminant (X ^ 3 * (X - 1) ^ 3 * (X + 1))
    (-(C ((a2 P - b2 P : ℝ) : ℂ) * X ^ 3 * (X - 1) ^ 2 * (X + 1) -
      C ((2 * a3 P + b1 P : ℝ) : ℂ) * X ^ 2 * (X - 1) ^ 3 * (X + 1)))
    (X * (X - 1) * d.N2Polynomial) (-d.N3Polynomial) d.N4Polynomial = _
  have hb : -(C ((a2 P - b2 P : ℝ) : ℂ) * X ^ 3 * (X - 1) ^ 2 * (X + 1) -
      C ((2 * a3 P + b1 P : ℝ) : ℂ) * X ^ 2 * (X - 1) ^ 3 * (X + 1)) =
      -(X ^ 2 * (X - 1) ^ 2 * (X + 1) * parameterCubic P) := by unfold parameterCubic; ring
  rw [hb]
  simpa only [AlgebraicData.deltaPolynomial, parameterCubic, neg_mul] using
    quarticDiscriminant_scaled X (X - 1) (X + 1) (parameterCubic P) d.N2Polynomial d.N3Polynomial d.N4Polynomial

theorem zeroDiscriminant_factor {P : Parameters} (d : AlgebraicData P) :
    familyDiscriminant (zeroCoefficients d) = (X - 1) ^ 6 * (X + 1) * d.deltaPolynomial := by
  dsimp only [familyDiscriminant, zeroCoefficients]
  change quarticDiscriminant ((X - 1) ^ 3 * (X + 1))
    (-(C ((a2 P - b2 P : ℝ) : ℂ) * X * (X - 1) ^ 2 * (X + 1) -
      C ((2 * a3 P + b1 P : ℝ) : ℂ) * (X - 1) ^ 3 * (X + 1)))
    ((X - 1) * d.N2Polynomial) (-d.N3Polynomial) (X * d.N4Polynomial) = _
  have hb : -(C ((a2 P - b2 P : ℝ) : ℂ) * X * (X - 1) ^ 2 * (X + 1) -
      C ((2 * a3 P + b1 P : ℝ) : ℂ) * (X - 1) ^ 3 * (X + 1)) =
      -((X - 1) ^ 2 * (X + 1) * parameterCubic P) := by unfold parameterCubic; ring
  rw [hb]
  simpa only [AlgebraicData.deltaPolynomial, parameterCubic] using
    discriminant_residue X (X - 1) (X + 1) (parameterCubic P) d.N2Polynomial d.N3Polynomial d.N4Polynomial

theorem oneDiscriminant_factor {P : Parameters} (d : AlgebraicData P) :
    familyDiscriminant (oneCoefficients d) = X ^ 6 * (X + 1) * d.deltaPolynomial := by
  dsimp only [familyDiscriminant, oneCoefficients]
  change quarticDiscriminant (X ^ 3 * (X + 1))
    (-(C ((a2 P - b2 P : ℝ) : ℂ) * X ^ 3 * (X + 1) -
      C ((2 * a3 P + b1 P : ℝ) : ℂ) * X ^ 2 * (X - 1) * (X + 1)))
    (X * d.N2Polynomial) (-d.N3Polynomial) ((X - 1) * d.N4Polynomial) = _
  have hb : -(C ((a2 P - b2 P : ℝ) : ℂ) * X ^ 3 * (X + 1) -
      C ((2 * a3 P + b1 P : ℝ) : ℂ) * X ^ 2 * (X - 1) * (X + 1)) =
      -(X ^ 2 * (X + 1) * parameterCubic P) := by unfold parameterCubic; ring
  rw [hb]
  have hh := discriminant_residue (X - 1) X (X + 1) (parameterCubic P) d.N2Polynomial d.N3Polynomial d.N4Polynomial
  rw [reducedDiscriminant_comm (X - 1) X] at hh
  simpa only [AlgebraicData.deltaPolynomial, parameterCubic] using hh

theorem polynomial_double_factor (p q k : ℂ[X]) (z : ℂ) (he : p = k * q) (hk : k.eval z ≠ 0)
    (h0 : p.eval z = 0) (h1 : p.derivative.eval z = 0) :
    q.eval z = 0 ∧ q.derivative.eval z = 0 := by
  rw [he, Polynomial.eval_mul] at h0
  have hq : q.eval z = 0 := (mul_eq_zero.mp h0).resolve_left hk
  refine ⟨hq, ?_⟩
  rw [he, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, hq, mul_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left hk

#print axioms physicalDiscriminant_factor
#print axioms zeroDiscriminant_factor
#print axioms oneDiscriminant_factor

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
