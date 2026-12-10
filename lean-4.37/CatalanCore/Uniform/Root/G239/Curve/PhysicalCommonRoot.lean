module
public import CatalanCore.Uniform.Root.G239.Curve.QuarticCommonRoot
public import CatalanCore.Uniform.Root.G239.Curve.BranchSimple
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Polynomial CatalanMeasure.Parametric

theorem quartic_common_root_of_discriminant_of_ne_zero (a b c d e : ℂ) (ha : a ≠ 0)
    (hq : quarticDiscriminant a b c d e = 0) :
    ∃ y : ℂ, a*y^4+b*y^3+c*y^2+d*y+e = 0 ∧
      4*a*y^3+3*b*y^2+2*c*y+d = 0 := by
  have hs : a^6*quarticDiscriminant 1 (b/a) (c/a) (d/a) (e/a) =
      quarticDiscriminant a b c d e := by
    unfold quarticDiscriminant
    field_simp [ha]
  have hn : quarticDiscriminant 1 (b/a) (c/a) (d/a) (e/a) = 0 :=
    (mul_eq_zero.mp (hs.trans hq)).resolve_left (pow_ne_zero 6 ha)
  obtain ⟨y,h0,h1⟩ := quartic_common_root_of_discriminant _ _ _ _ hn
  refine ⟨y,?_,?_⟩
  · have hh := congrArg (fun z => a*z) h0
    field_simp [ha] at hh
    linear_combination hh
  · have hh := congrArg (fun z => a*z) h1
    field_simp [ha] at hh
    linear_combination hh

namespace AlgebraicData

theorem branchPolynomial_zero_iff_branch {P : Parameters} (d : AlgebraicData P)
    (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) (hm : z ≠ -1) :
    d.branchPolynomial.eval z = 0 ↔ IsBranchValue d z := by
  constructor
  · intro hq
    have hd : d.physicalDiscriminant.eval z = 0 := by
      rw [physicalDiscriminant_factor,← branchPolynomial_factor]
      simp [hq]
    have ha : leadingTPolynomial.eval z ≠ 0 := by
      have hp : z+1 ≠ 0 := by intro hh; apply hm; linear_combination hh
      simpa [leadingTPolynomial] using mul_ne_zero
        (mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 3 (sub_ne_zero.mpr h1))) hp
    have hdisc : quarticDiscriminant (leadingTPolynomial.eval z)
        ((cubicTPolynomial P).eval z) (d.quadraticTPolynomial.eval z)
        ((-d.N3Polynomial).eval z) (d.N4Polynomial.eval z) = 0 := by
      simpa [physicalDiscriminant,quarticDiscriminant] using hd
    obtain ⟨y,hy,hdy⟩ := quartic_common_root_of_discriminant_of_ne_zero _ _ _ _ _ ha hdisc
    refine ⟨y,?_,?_⟩
    · simpa [G,GPolynomial_t_coefficients] using hy
    · simp [Gy,GPolynomial_t_coefficients,Polynomial.derivative_mul,Polynomial.derivative_pow]
      simp only [Polynomial.eval_neg] at hdy
      linear_combination hdy
  · rintro ⟨y,hy,hdy⟩
    exact (d.branchPolynomial_zero_iff z h0 h1).mpr
      (d.deltaPolynomial_zero_of_multiple y z h0 h1 hm hy hdy)
end AlgebraicData
#print axioms AlgebraicData.branchPolynomial_zero_iff_branch
end CatalanCore.Uniform.Root.G239.Curve
