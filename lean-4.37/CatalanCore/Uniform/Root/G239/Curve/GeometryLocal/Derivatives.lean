module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Parameters

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open Polynomial AlgebraicData CatalanMeasure.Parametric

noncomputable def zeroYParameter {P : Parameters} (d : AlgebraicData P) (r : ℂ) : ℂ[X] :=
  (X-1)^3*(X+1)*C (4*r^3)-
    (C ((a2 P-b2 P : ℝ) : ℂ)*X*(X-1)^2*(X+1)-
      C ((2*a3 P+b1 P : ℝ) : ℂ)*(X-1)^3*(X+1))*C (3*r^2)+
    (X-1)*d.N2Polynomial*C (2*r)-d.N3Polynomial

noncomputable def infinityYParameter {P : Parameters} (d : AlgebraicData P) (r : ℂ) : ℂ[X] :=
  (1-X)^3*(1+X)*C (4*r^3)-
    (C ((a2 P-b2 P : ℝ) : ℂ)*(1-X)^2*(1+X)-
      C ((2*a3 P+b1 P : ℝ) : ℂ)*(1-X)^3*(1+X))*C (3*r^2)+
    (1-X)*(C ((A0 P : ℝ) : ℂ)*X^3+C (d.A1 : ℂ)*X^2+C (d.v 0 : ℂ)*X+C ((A3 P : ℝ) : ℂ))*C (2*r)-
    (C ((B0 P : ℝ) : ℂ)*X^4+C (d.B1 : ℂ)*X^3+C (d.v 1 : ℂ)*X^2+C (d.v 2 : ℂ)*X+C ((B4 P : ℝ) : ℂ))

theorem zeroYParameter_eval {P : Parameters} (d : AlgebraicData P) (r z : ℂ) :
    (zeroYParameter d r).eval z=(d.zeroPolynomial z).derivative.eval (r : ℂ) := by
  simp [zeroYParameter,zeroPolynomial,N2Polynomial,N3Polynomial,N2,N3,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow] <;> ring

theorem infinityYParameter_eval {P : Parameters} (d : AlgebraicData P) (r z : ℂ) :
    (infinityYParameter d r).eval z=(d.infinityPolynomial z).derivative.eval (r : ℂ) := by
  simp [infinityYParameter,infinityPolynomial,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow] <;> ring

theorem zero_YY {P : Parameters} (d : AlgebraicData P) (r : ℝ) :
    (d.zeroPolynomial 0).derivative.derivative.eval (r : ℂ)=(zeroYY P r : ℂ) := by
  simp [zeroPolynomial,zeroYY,N2,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  all_goals ring

theorem infinity_YY {P : Parameters} (d : AlgebraicData P) (r : ℝ) :
    (d.infinityPolynomial 0).derivative.derivative.eval (r : ℂ)=(infinityYY P r : ℂ) := by
  simp [infinityPolynomial,infinityYY,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  all_goals ring

theorem zero_TT {P : Parameters} (d : AlgebraicData P) (r : ℝ) :
    deriv (fun z => deriv (fun u => (d.zeroPolynomial u).eval (r : ℂ)) z) 0=(d.localTT r : ℂ) := by
  rw [parameter_second_derivative (fun z => (zeroParameter_eval d r z).symm)]
  norm_num [zeroParameter,N2Polynomial,N3Polynomial,N4Polynomial,localTT,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  all_goals ring

theorem infinity_TT {P : Parameters} (d : AlgebraicData P) (r : ℝ) :
    deriv (fun z => deriv (fun u => (d.infinityPolynomial u).eval (r : ℂ)) z) 0=(d.localTT r : ℂ) := by
  rw [parameter_second_derivative (fun z => (infinityParameter_eval d r z).symm)]
  norm_num [infinityParameter,localTT,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  all_goals ring

theorem zero_YT {P : Parameters} (d : AlgebraicData P) (r : ℝ) :
    deriv (fun z => (d.zeroPolynomial z).derivative.eval (r : ℂ)) 0=(d.zeroYT r : ℂ) := by
  rw [parameter_derivative (fun z => (zeroYParameter_eval d r z).symm)]
  norm_num [zeroYParameter,N2Polynomial,N3Polynomial,zeroYT,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  all_goals ring

theorem infinity_YT {P : Parameters} (d : AlgebraicData P) (r : ℝ) :
    deriv (fun z => (d.infinityPolynomial z).derivative.eval (r : ℂ)) 0=(d.infinityYT r : ℂ) := by
  rw [parameter_derivative (fun z => (infinityYParameter_eval d r z).symm)]
  norm_num [infinityYParameter,infinityYT,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  all_goals ring

theorem zero_T {P : Parameters} (d : AlgebraicData P) :
    deriv (fun z => (d.zeroPolynomial z).eval (-(a3 P : ℂ))) 0=0 := by
  rw [parameter_derivative (fun z => (zeroParameter_eval d (-(a3 P : ℂ)) z).symm)]
  norm_num [zeroParameter,N2Polynomial,N3Polynomial,N4Polynomial,C0,A0,B0,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  all_goals ring

theorem infinity_T {P : Parameters} (d : AlgebraicData P) (hn : (P.n0 : ℝ) ≠ 0) :
    deriv (fun z => (d.infinityPolynomial z).eval (-(beta P : ℂ))) 0=0 := by
  rw [parameter_derivative (fun z => (infinityParameter_eval d (-(beta P : ℂ)) z).symm)]
  have hb : 2*a3 P+b1 P-a2 P+b2 P-a1 P-2*beta P=0 := by
    unfold beta a1 a2 a3 b1 b2
    field_simp [hn]
    ring
  have hbc : 2*(a3 P : ℂ)+(b1 P : ℂ)-(a2 P : ℂ)+(b2 P : ℂ)-(a1 P : ℂ)-2*(beta P : ℂ)=0 := by
    exact_mod_cast hb
  norm_num [infinityParameter,C2,A3,B4,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  linear_combination (2*(beta P : ℂ)^3)*hbc

theorem one_T {P : Parameters} (d : AlgebraicData P) :
    deriv (fun z => (d.onePolynomial z).eval ((a2 P : ℂ)/2)) 1=(d.oneBranchDerivative : ℂ) := by
  rw [parameter_derivative (fun z => (oneParameter_eval d ((a2 P : ℂ)/2) z).symm)]
  norm_num [oneParameter,N2Polynomial,N3Polynomial,N4Polynomial,oneBranchDerivative,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
  all_goals push_cast
  all_goals ring

#print axioms zero_TT
#print axioms zero_T
#print axioms one_T

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
