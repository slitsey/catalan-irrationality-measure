module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Boundary

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
open Polynomial CatalanMeasure.Parametric

noncomputable def dividedQuartic {P : Parameters} (d : AlgebraicData P) (a b t : ℂ) : ℂ :=
  t^3*(t-1)^3*(t+1)*(a^3+a^2*b+a*b^2+b^3) -
    (((a2 P-b2 P : ℝ) : ℂ)*t^3*(t-1)^2*(t+1)-
      ((2*a3 P+b1 P : ℝ) : ℂ)*t^2*(t-1)^3*(t+1))*(a^2+a*b+b^2) +
    t*(t-1)*d.N2 t*(a+b)-d.N3 t

theorem sub_G_eq_divided {P : Parameters} (d : AlgebraicData P) (a b t : ℂ) :
    d.G a t-d.G b t = (a-b)*d.dividedQuartic a b t := by
  simp only [G,GPolynomial,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  unfold dividedQuartic
  ring

theorem divided_same {P : Parameters} (d : AlgebraicData P) (a t : ℂ) :
    d.dividedQuartic a a t = d.Gy a t := by
  simp [Gy,GPolynomial,dividedQuartic,Polynomial.derivative_mul,Polynomial.derivative_pow]
  <;> ring

theorem continuous_dividedQuartic {P : Parameters} (d : AlgebraicData P) :
    Continuous (fun p : ℂ × ℂ × ℂ => d.dividedQuartic p.1 p.2.1 p.2.2) := by
  unfold dividedQuartic N2 N3
  fun_prop

#print axioms sub_G_eq_divided
#print axioms divided_same
end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
