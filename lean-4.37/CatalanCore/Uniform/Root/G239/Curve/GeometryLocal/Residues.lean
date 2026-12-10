module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Parameters

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open Polynomial AlgebraicData CatalanMeasure.Parametric CatalanCore.GNV

theorem zero_residue_values (d : AlgebraicData g239) :
    (d.zeroPolynomial 0).eval (-(a3 g239 : ℂ))=0 ∧
    (d.zeroPolynomial 0).derivative.eval (-(a3 g239 : ℂ))=0 ∧
    (d.zeroPolynomial 0).derivative.derivative.eval (-(a3 g239 : ℂ)) ≠ 0 := by
  norm_num [zeroPolynomial,N2,N3,N4,A0,B0,a3,b1,a2,b2,g239,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.derivative_C,Polynomial.derivative_X]

theorem infinity_residue_values (d : AlgebraicData g239) :
    (d.infinityPolynomial 0).eval (-(beta g239 : ℂ))=0 ∧
    (d.infinityPolynomial 0).derivative.eval (-(beta g239 : ℂ))=0 ∧
    (d.infinityPolynomial 0).derivative.derivative.eval (-(beta g239 : ℂ)) ≠ 0 := by
  norm_num [infinityPolynomial,A3,B4,a1,a3,beta,b1,b2,a2,g239,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.derivative_C,Polynomial.derivative_X]

theorem one_residue_values (d : AlgebraicData g239) :
    (d.onePolynomial 1).eval ((a2 g239 : ℂ)/2)=0 ∧
    (d.onePolynomial 1).derivative.eval ((a2 g239 : ℂ)/2)=0 ∧
    (d.onePolynomial 1).derivative.derivative.eval ((a2 g239 : ℂ)/2) ≠ 0 := by
  norm_num [onePolynomial,N2,N3,N4,A1,B1,A0,A3,B0,B4,a1,a3,beta,b1,b2,a2,g239,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.derivative_C,Polynomial.derivative_X]
  constructor
  · ring
  constructor
  · ring
  · ring_nf
    norm_num

#print axioms zero_residue_values
#print axioms infinity_residue_values
#print axioms one_residue_values

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
