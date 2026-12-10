module

public import CatalanCore.Uniform.Root.G239.Curve.BranchPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.GeometryBranchExistence

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

theorem branchPolynomial_zero_iff {P : Parameters} (d : AlgebraicData P) (z : ℂ)
    (h0 : z≠0) (h1 : z≠1) :
    d.branchPolynomial.eval z=0 ↔ d.deltaPolynomial.eval z=0 := by
  have hf : branchPoleFactor.eval z≠0 := by
    simpa only [branchPoleFactor,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one] using
      mul_ne_zero (pow_ne_zero 2 h0) (sub_ne_zero.mpr h1)
  have hh := congrArg (Polynomial.eval z) (branchPolynomial_factor d)
  rw [Polynomial.eval_mul] at hh
  constructor
  · intro hz
    rw [← hh,hz,mul_zero]
  · intro hz
    exact (mul_eq_zero.mp (hh.trans hz)).resolve_left hf

theorem deltaPolynomial_real_eval {P : Parameters} (d : AlgebraicData P) (t : ℝ) :
    d.deltaPolynomial.eval (t : ℂ)=
      ((reducedDiscriminant t (t-1) (t+1)
        ((a2 P-b2 P)*t-(2*a3 P+b1 P)*(t-1)) (d.N2Real t) (d.N3Real t) (d.N4Real t) : ℝ) : ℂ) := by
  rw [deltaPolynomial_eval]
  simp [reducedDiscriminant,N2Real,N3Real,N4Real,N2,N3,N4]

theorem deltaPolynomial_ne_zero_of_branch_value {P : Parameters} (d : AlgebraicData P) (t : ℝ)
    (ht : d.branchDiscriminant t≠0) : d.deltaPolynomial≠0 := by
  intro hz
  have hv : d.deltaPolynomial.eval (t : ℂ)=0 := by simp [hz]
  rw [deltaPolynomial_real_eval] at hv
  have hn : reducedDiscriminant t (t-1) (t+1)
      ((a2 P-b2 P)*t-(2*a3 P+b1 P)*(t-1)) (d.N2Real t) (d.N3Real t) (d.N4Real t)=0 := by
    exact_mod_cast hv
  apply ht
  simp only [branchDiscriminant,hn,zero_div]

theorem branchPolynomial_ne_zero_of_branch_value {P : Parameters} (d : AlgebraicData P) (t : ℝ)
    (ht : d.branchDiscriminant t≠0) : d.branchPolynomial≠0 := by
  intro hz
  apply deltaPolynomial_ne_zero_of_branch_value d t ht
  rw [← branchPolynomial_factor d,hz,mul_zero]

#print axioms branchPolynomial_ne_zero_of_branch_value

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
