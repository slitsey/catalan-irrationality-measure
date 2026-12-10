module

public import CatalanCore.Uniform.Root.G239.Curve.Coefficients

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

/-- `t*G(r/t,t)`, with the apparent denominator removed. -/
noncomputable def zeroPolynomial {P : Parameters} (d : AlgebraicData P) (t : ℂ) : ℂ[X] :=
  C ((t-1)^3*(t+1))*X^4-
    C (((a2 P-b2 P : ℝ) : ℂ)*t*(t-1)^2*(t+1)-
      ((2*a3 P+b1 P : ℝ) : ℂ)*(t-1)^3*(t+1))*X^3+
    C ((t-1)*d.N2 t)*X^2-C (d.N3 t)*X+C (t*d.N4 t)

/-- `(t-1)*G(r/(t-1),t)`, with the apparent denominator removed. -/
noncomputable def onePolynomial {P : Parameters} (d : AlgebraicData P) (t : ℂ) : ℂ[X] :=
  C (t^3*(t+1))*X^4-
    C (((a2 P-b2 P : ℝ) : ℂ)*t^3*(t+1)-
      ((2*a3 P+b1 P : ℝ) : ℂ)*t^2*(t-1)*(t+1))*X^3+
    C (t*d.N2 t)*X^2-C (d.N3 t)*X+C ((t-1)*d.N4 t)

/-- The reciprocal polynomial `r^4*G(1/r,t)`. -/
noncomputable def reciprocalPolynomial {P : Parameters} (d : AlgebraicData P) (t : ℂ) : ℂ[X] :=
  C (t^3*(t-1)^3*(t+1))-
    C (((a2 P-b2 P : ℝ) : ℂ)*t^3*(t-1)^2*(t+1)-
      ((2*a3 P+b1 P : ℝ) : ℂ)*t^2*(t-1)^3*(t+1))*X+
    C (t*(t-1)*d.N2 t)*X^2-C (d.N3 t)*X^3+C (d.N4 t)*X^4

/-- `u^3*G(r*u,1/u)`, the local polynomial at infinity. -/
noncomputable def infinityPolynomial {P : Parameters} (d : AlgebraicData P) (u : ℂ) : ℂ[X] :=
  C ((1-u)^3*(1+u))*X^4-
    C (((a2 P-b2 P : ℝ) : ℂ)*(1-u)^2*(1+u)-
      ((2*a3 P+b1 P : ℝ) : ℂ)*(1-u)^3*(1+u))*X^3+
    C ((1-u)*((A0 P : ℂ)*u^3+(d.A1 : ℂ)*u^2+(d.v 0 : ℂ)*u+A3 P))*X^2-
    C ((B0 P : ℂ)*u^4+(d.B1 : ℂ)*u^3+(d.v 1 : ℂ)*u^2+(d.v 2 : ℂ)*u+B4 P)*X+
    C ((d.C0 : ℂ)*u^3+(d.v 3 : ℂ)*u^2+(d.C2 : ℂ)*u)

/-- An ordinary double point with two nonvertical normalized branches. -/
def OrdinaryLocalNode (F : ℂ → ℂ[X]) (r t : ℂ) : Prop :=
  (F t).eval r=0 ∧ (F t).derivative.eval r=0 ∧
  deriv (fun z => (F z).eval r) t=0 ∧ (F t).derivative.derivative.eval r≠0 ∧
  (F t).derivative.derivative.eval r*
      deriv (fun z => deriv (fun u => (F u).eval r) z) t-
    (deriv (fun z => (F z).derivative.eval r) t)^2≠0

/-- A simple ramification point in the finite residue coordinate. -/
def SimpleLocalBranch (F : ℂ → ℂ[X]) (r t : ℂ) : Prop :=
  (F t).eval r=0 ∧ (F t).derivative.eval r=0 ∧
  (F t).derivative.derivative.eval r≠0 ∧ deriv (fun z => (F z).eval r) t≠0

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
