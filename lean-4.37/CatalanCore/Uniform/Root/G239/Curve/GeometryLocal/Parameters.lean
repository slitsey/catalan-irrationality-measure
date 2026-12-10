module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Defs
public import CatalanCore.Uniform.Root.G239.Curve.GeometryValues
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalDerivatives

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open Polynomial AlgebraicData CatalanMeasure.Parametric

noncomputable def zeroParameter {P : Parameters} (d : AlgebraicData P) (r : ℂ) : ℂ[X] :=
  (X-1)^3*(X+1)*C (r^4)-
    (C ((a2 P-b2 P : ℝ) : ℂ)*X*(X-1)^2*(X+1)-
      C ((2*a3 P+b1 P : ℝ) : ℂ)*(X-1)^3*(X+1))*C (r^3)+
    (X-1)*d.N2Polynomial*C (r^2)-d.N3Polynomial*C r+X*d.N4Polynomial

noncomputable def oneParameter {P : Parameters} (d : AlgebraicData P) (r : ℂ) : ℂ[X] :=
  X^3*(X+1)*C (r^4)-
    (C ((a2 P-b2 P : ℝ) : ℂ)*X^3*(X+1)-
      C ((2*a3 P+b1 P : ℝ) : ℂ)*X^2*(X-1)*(X+1))*C (r^3)+
    X*d.N2Polynomial*C (r^2)-d.N3Polynomial*C r+(X-1)*d.N4Polynomial

noncomputable def infinityParameter {P : Parameters} (d : AlgebraicData P) (r : ℂ) : ℂ[X] :=
  (1-X)^3*(1+X)*C (r^4)-
    (C ((a2 P-b2 P : ℝ) : ℂ)*(1-X)^2*(1+X)-
      C ((2*a3 P+b1 P : ℝ) : ℂ)*(1-X)^3*(1+X))*C (r^3)+
    (1-X)*(C ((A0 P : ℝ) : ℂ)*X^3+C (d.A1 : ℂ)*X^2+C (d.v 0 : ℂ)*X+C ((A3 P : ℝ) : ℂ))*C (r^2)-
    (C ((B0 P : ℝ) : ℂ)*X^4+C (d.B1 : ℂ)*X^3+C (d.v 1 : ℂ)*X^2+C (d.v 2 : ℂ)*X+C ((B4 P : ℝ) : ℂ))*C r+
    C (d.C0 : ℂ)*X^3+C (d.v 3 : ℂ)*X^2+C (d.C2 : ℂ)*X

theorem zeroParameter_eval {P : Parameters} (d : AlgebraicData P) (r z : ℂ) :
    (zeroParameter d r).eval z=(d.zeroPolynomial z).eval r := by
  simp [zeroParameter,zeroPolynomial,N2Polynomial,N3Polynomial,N4Polynomial,N2,N3,N4] <;> ring

theorem oneParameter_eval {P : Parameters} (d : AlgebraicData P) (r z : ℂ) :
    (oneParameter d r).eval z=(d.onePolynomial z).eval r := by
  simp [oneParameter,onePolynomial,N2Polynomial,N3Polynomial,N4Polynomial,N2,N3,N4] <;> ring

theorem infinityParameter_eval {P : Parameters} (d : AlgebraicData P) (r z : ℂ) :
    (infinityParameter d r).eval z=(d.infinityPolynomial z).eval r := by
  simp [infinityParameter,infinityPolynomial] <;> ring

theorem parameter_derivative {F : ℂ → ℂ[X]} {p : ℂ[X]} {r : ℂ}
    (he : ∀ z, (F z).eval r=p.eval z) (t : ℂ) :
    deriv (fun z => (F z).eval r) t=p.derivative.eval t := by
  have hf : (fun z => (F z).eval r)=fun z => p.eval z := funext he
  rw [hf]
  exact Polynomial.deriv p

theorem parameter_second_derivative {F : ℂ → ℂ[X]} {p : ℂ[X]} {r : ℂ}
    (he : ∀ z, (F z).eval r=p.eval z) (t : ℂ) :
    deriv (fun z => deriv (fun u => (F u).eval r) z) t=p.derivative.derivative.eval t := by
  have hf : (fun z => deriv (fun u => (F u).eval r) z)=fun z => p.derivative.eval z :=
    funext (parameter_derivative he)
  rw [hf]
  exact Polynomial.deriv p.derivative

#print axioms parameter_second_derivative

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
