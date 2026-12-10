module
public import CatalanCore.Uniform.Root.G239.Curve.BranchExhaustion
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDerivativeFactor
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Polynomial AlgebraicData CatalanMeasure.Parametric

theorem branchRoot_ne_minus_one (t : NodeParameter) (i : Fin 6) : branchRoot t i ≠ -1 := by
  have hh := branchRoot_bracket t i
  intro he
  rw [he] at hh
  fin_cases i <;> norm_num [familyBranchLower,familyBranchUpper] at hh

theorem branchRoot_derivative_ne_zero (t : NodeParameter) (i : Fin 6) :
    (familyData t).branchPolynomial.derivative.eval (branchRoot t i : ℂ) ≠ 0 := by
  intro hd
  have hh := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
    (family_branchPolynomial_ne_zero t)).mpr ⟨branchRoot_zero t i,hd⟩
  rw [branchRoot_multiplicity] at hh
  exact (lt_irrefl 1) hh

theorem branchRoot_physical_derivative_ne_zero (t : NodeParameter) (i : Fin 6) :
    (familyData t).physicalDiscriminant.derivative.eval (branchRoot t i : ℂ) ≠ 0 := by
  let z : ℂ := branchRoot t i
  have hz0 : z ≠ 0 := by change (branchRoot t i : ℂ) ≠ 0; exact_mod_cast (branchRoot_nopole t i).1
  have hz1 : z ≠ 1 := by change (branchRoot t i : ℂ) ≠ 1; exact_mod_cast (branchRoot_nopole t i).2
  have hzm : z ≠ -1 := by change (branchRoot t i : ℂ) ≠ -1; exact_mod_cast branchRoot_ne_minus_one t i
  have hzp : z+1 ≠ 0 := by intro hh; apply hzm; linear_combination hh
  have hf : (X^6*(X-1)^6*(X+1)*branchPoleFactor : ℂ[X]).eval z ≠ 0 := by
    simpa [branchPoleFactor] using
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hz0)
        (pow_ne_zero 6 (sub_ne_zero.mpr hz1))) hzp)
        (mul_ne_zero (pow_ne_zero 2 hz0) (sub_ne_zero.mpr hz1))
  have he : (familyData t).physicalDiscriminant =
      (X^6*(X-1)^6*(X+1)*branchPoleFactor)*(familyData t).branchPolynomial := by
    rw [physicalDiscriminant_factor,← branchPolynomial_factor]
    ring
  intro hd
  have hv : (familyData t).physicalDiscriminant.eval z = 0 := by
    rw [he,Polynomial.eval_mul]
    simp [show (familyData t).branchPolynomial.eval z = 0 from branchRoot_zero t i]
  rw [he] at hd hv
  exact branchRoot_derivative_ne_zero t i (eval_derivative_zero_of_product _ _ z hf hv hd).2

namespace AlgebraicData

theorem GPolynomial_t_coefficients {P : Parameters} (d : AlgebraicData P) (t : ℂ) :
    d.GPolynomial t = C (leadingTPolynomial.eval t)*X^4+
      C ((cubicTPolynomial P).eval t)*X^3+C (d.quadraticTPolynomial.eval t)*X^2+
      C ((-d.N3Polynomial).eval t)*X+C (d.N4Polynomial.eval t) := by
  simp [GPolynomial,leadingTPolynomial,cubicTPolynomial,quadraticTPolynomial,
    N2Polynomial,N3Polynomial,N4Polynomial,N2,N3,N4]
  ring

theorem physicalDiscriminant_derivative_zero_of_Gyy {P : Parameters}
    (d : AlgebraicData P) (y t : ℂ) (h : d.G y t = 0) (hy : d.Gy y t = 0)
    (hyy : d.Gyy y t = 0) : d.physicalDiscriminant.derivative.eval t = 0 := by
  have hh := quarticDiscriminant_derivative_factor leadingTPolynomial (cubicTPolynomial P)
    d.quadraticTPolynomial (-d.N3Polynomial) d.N4Polynomial y t
  have h0 : leadingTPolynomial.eval t*y^4+(cubicTPolynomial P).eval t*y^3+
      d.quadraticTPolynomial.eval t*y^2+(-d.N3Polynomial).eval t*y+d.N4Polynomial.eval t = 0 := by
    simpa [G,GPolynomial_t_coefficients] using h
  have h1 : 4*leadingTPolynomial.eval t*y^3+3*(cubicTPolynomial P).eval t*y^2+
      2*d.quadraticTPolynomial.eval t*y+(-d.N3Polynomial).eval t = 0 := by
    simp [Gy,GPolynomial_t_coefficients,Polynomial.derivative_mul,Polynomial.derivative_pow] at hy
    simp only [Polynomial.eval_neg]
    linear_combination hy
  have h2 : 12*leadingTPolynomial.eval t*y^2+6*(cubicTPolynomial P).eval t*y+
      2*d.quadraticTPolynomial.eval t = 0 := by
    simp [Gyy,GPolynomial_t_coefficients,Polynomial.derivative_mul,Polynomial.derivative_pow] at hyy
    linear_combination hyy
  have hf := hh h0 h1
  rw [h2] at hf
  change 2*d.physicalDiscriminant.derivative.eval t = _ at hf
  linear_combination (1/2:ℂ)*hf
end AlgebraicData

theorem branchRoot_nondegenerate (t : NodeParameter) (i : Fin 6) (y : ℂ)
    (h : (familyData t).G y (branchRoot t i) = 0)
    (hy : (familyData t).Gy y (branchRoot t i) = 0) :
    (familyData t).Gyy y (branchRoot t i) ≠ 0 ∧ (familyData t).Gt y (branchRoot t i) ≠ 0 := by
  constructor
  · intro hyy
    exact branchRoot_physical_derivative_ne_zero t i
      ((familyData t).physicalDiscriminant_derivative_zero_of_Gyy y _ h hy hyy)
  · intro ht
    exact branchRoot_physical_derivative_ne_zero t i
      ((familyData t).physicalDiscriminant_derivative_zero y _ h hy ht)
#print axioms branchRoot_nondegenerate
end CatalanCore.Uniform.Root.G239.Curve
