module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Residues
public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Derivatives
public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.MinusOne

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open Polynomial AlgebraicData CatalanMeasure.Parametric CatalanCore.GNV

theorem zero_hessian_value {P : Parameters} (d : AlgebraicData P) :
    (d.zeroPolynomial 0).derivative.derivative.eval (-(a3 P : ℂ))*
      deriv (fun z => deriv (fun u => (d.zeroPolynomial u).eval (-(a3 P : ℂ))) z) 0-
      (deriv (fun z => (d.zeroPolynomial z).derivative.eval (-(a3 P : ℂ))) 0)^2=
      (d.zeroHessian : ℂ) := by
  rw [← Complex.ofReal_neg,zero_YY,zero_TT,zero_YT]
  simp only [zeroHessian,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]

theorem infinity_hessian_value {P : Parameters} (d : AlgebraicData P) :
    (d.infinityPolynomial 0).derivative.derivative.eval (-(beta P : ℂ))*
      deriv (fun z => deriv (fun u => (d.infinityPolynomial u).eval (-(beta P : ℂ))) z) 0-
      (deriv (fun z => (d.infinityPolynomial z).derivative.eval (-(beta P : ℂ))) 0)^2=
      (d.infinityHessian : ℂ) := by
  rw [← Complex.ofReal_neg,infinity_YY,infinity_TT,infinity_YT]
  simp only [infinityHessian,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]

theorem zero_local_node (d : AlgebraicData g239) (hh : d.zeroHessian ≠ 0) :
    OrdinaryLocalNode d.zeroPolynomial (-(a3 g239 : ℂ)) 0 := by
  obtain ⟨hr,hy,hyy⟩ := zero_residue_values d
  refine ⟨hr,hy,zero_T d,hyy,?_⟩
  rw [zero_hessian_value]
  exact_mod_cast hh

theorem infinity_local_node (d : AlgebraicData g239) (hh : d.infinityHessian ≠ 0) :
    OrdinaryLocalNode d.infinityPolynomial (-(beta g239 : ℂ)) 0 := by
  obtain ⟨hr,hy,hyy⟩ := infinity_residue_values d
  refine ⟨hr,hy,infinity_T d (by norm_num [g239]),hyy,?_⟩
  rw [infinity_hessian_value]
  exact_mod_cast hh

theorem one_local_branch (d : AlgebraicData g239) (hh : d.oneBranchDerivative ≠ 0) :
    SimpleLocalBranch d.onePolynomial ((a2 g239 : ℂ)/2) 1 := by
  obtain ⟨hr,hy,hyy⟩ := one_residue_values d
  refine ⟨hr,hy,hyy,?_⟩
  rw [one_T]
  exact_mod_cast hh

#print axioms zero_local_node
#print axioms infinity_local_node
#print axioms one_local_branch

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
