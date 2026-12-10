module

public import CatalanCore.Uniform.Root.G239.Curve.Coefficients

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

noncomputable def N2Polynomial {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  C ((A0 P : ℝ) : ℂ)+C (d.A1 : ℂ)*X+C (d.v 0 : ℂ)*X^2+C ((A3 P : ℝ) : ℂ)*X^3
noncomputable def N3Polynomial {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  C ((B0 P : ℝ) : ℂ)+C (d.B1 : ℂ)*X+C (d.v 1 : ℂ)*X^2+C (d.v 2 : ℂ)*X^3+C ((B4 P : ℝ) : ℂ)*X^4
noncomputable def N4Polynomial {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  C (d.C0 : ℂ)+C (d.v 3 : ℂ)*X+C (d.C2 : ℂ)*X^2

noncomputable def GAsTPolynomial {P : Parameters} (d : AlgebraicData P) (y : ℂ) : ℂ[X] :=
  X^3*(X-1)^3*(X+1)*C (y^4)-
    (C ((a2 P-b2 P : ℝ) : ℂ)*X^3*(X-1)^2*(X+1)-
      C ((2*a3 P+b1 P : ℝ) : ℂ)*X^2*(X-1)^3*(X+1))*C (y^3)+
    X*(X-1)*d.N2Polynomial*C (y^2)-d.N3Polynomial*C y+d.N4Polynomial

theorem GAsTPolynomial_eval {P : Parameters} (d : AlgebraicData P) (y t : ℂ) :
    (d.GAsTPolynomial y).eval t=d.G y t := by
  simp only [GAsTPolynomial,N2Polynomial,N3Polynomial,N4Polynomial,G,GPolynomial,N2,N3,N4,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one] <;> ring

theorem Gt_polynomial {P : Parameters} (d : AlgebraicData P) (y t : ℂ) :
    d.Gt y t=(d.GAsTPolynomial y).derivative.eval t := by
  have h : (fun z => d.G y z)=(fun z => (d.GAsTPolynomial y).eval z) := by
    funext z
    exact (GAsTPolynomial_eval d y z).symm
  rw [Gt,h]
  exact Polynomial.deriv _

theorem Gy_formula {P : Parameters} (d : AlgebraicData P) (y t : ℂ) :
    d.Gy y t = 4*(t^3*(t-1)^3*(t+1))*y^3-
      3*(((a2 P-b2 P : ℝ) : ℂ)*t^3*(t-1)^2*(t+1)-
        ((2*a3 P+b1 P : ℝ) : ℂ)*t^2*(t-1)^3*(t+1))*y^2+
      2*(t*(t-1)*d.N2 t)*y-d.N3 t := by
  simp only [Gy,GPolynomial,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_C_mul,Polynomial.derivative_C,Polynomial.derivative_X_pow,
    Polynomial.derivative_X,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_zero,Nat.cast_ofNat,
    Nat.reduceSub,pow_zero,pow_one,mul_one,zero_add,add_zero,sub_zero]
  <;> ring

#print axioms GAsTPolynomial_eval
#print axioms Gt_polynomial
#print axioms Gy_formula

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
