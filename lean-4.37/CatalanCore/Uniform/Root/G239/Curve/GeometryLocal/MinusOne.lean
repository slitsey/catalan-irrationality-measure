module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Parameters

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open Polynomial AlgebraicData CatalanMeasure.Parametric

theorem separable_quadratic_of_discriminant (a b c : ℂ) (hd : b^2-4*a*c ≠ 0) :
    (C a*X^2+C b*X+C c).Separable := by
  rw [Polynomial.separable_def']
  refine ⟨C ((-4*a)/(b^2-4*a*c)),C ((b^2-4*a*c)⁻¹)*(C (2*a)*X+C b),?_⟩
  apply Polynomial.funext
  intro z
  simp only [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.derivative_C,Polynomial.derivative_X,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_zero]
  norm_num
  field_simp [hd]
  <;> ring

theorem minus_one_local_branch {P : Parameters} (d : AlgebraicData P)
    (hn : d.N2Real (-1)<0) : SimpleLocalBranch d.reciprocalPolynomial 0 (-1) := by
  have h2 : d.N2 (-1) ≠ 0 := by
    have hh : (d.N2Real (-1) : ℂ) ≠ 0 := by exact_mod_cast ne_of_lt hn
    simpa [N2Real,N2] using hh
  have hyy : (d.reciprocalPolynomial (-1)).derivative.derivative.eval 0=4*d.N2 (-1) := by
    norm_num [reciprocalPolynomial,Polynomial.derivative_add,Polynomial.derivative_sub,
      Polynomial.derivative_mul,Polynomial.derivative_pow]
    ring
  have ht : deriv (fun z => (d.reciprocalPolynomial z).eval 0) (-1)=8 := by
    have he (z : ℂ) : (d.reciprocalPolynomial z).eval 0=(X^3*(X-1)^3*(X+1) : ℂ[X]).eval z := by
      simp [reciprocalPolynomial]
    rw [parameter_derivative he]
    norm_num [Polynomial.derivative_mul,Polynomial.derivative_pow]
  refine ⟨?_,?_,?_,?_⟩
  · simp [reciprocalPolynomial]
  · norm_num [reciprocalPolynomial,Polynomial.derivative_add,Polynomial.derivative_sub,
      Polynomial.derivative_mul,Polynomial.derivative_pow]
  · rw [hyy]
    exact mul_ne_zero (by norm_num) h2
  · rw [ht]
    norm_num

theorem minus_one_regular {P : Parameters} (d : AlgebraicData P)
    (hn : d.N2Real (-1)<0) (hd : 0<d.minusOneDiscriminant) :
    (d.GPolynomial (-1)).natDegree=2 ∧ (d.GPolynomial (-1)).Separable := by
  have h2 : d.N2 (-1) ≠ 0 := by
    have hh : (d.N2Real (-1) : ℂ) ≠ 0 := by exact_mod_cast ne_of_lt hn
    simpa [N2Real,N2] using hh
  have he : d.GPolynomial (-1)=C (2*d.N2 (-1))*X^2+C (-d.N3 (-1))*X+C (d.N4 (-1)) := by
    norm_num [GPolynomial]
    ring
  rw [he]
  refine ⟨Polynomial.natDegree_quadratic (mul_ne_zero (by norm_num) h2),?_⟩
  apply separable_quadratic_of_discriminant
  have hcast : (d.minusOneDiscriminant : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
  convert hcast using 1
  simp [minusOneDiscriminant,N2Real,N3Real,N4Real,N2,N3,N4]
  ring

#print axioms minus_one_local_branch
#print axioms minus_one_regular

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
