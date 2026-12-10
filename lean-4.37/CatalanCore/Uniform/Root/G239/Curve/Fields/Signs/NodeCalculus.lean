module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Bivariate

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric
open scoped ContDiff

theorem AlgebraicData.contDiff_G {P : CatalanMeasure.Parametric.Parameters} (d : AlgebraicData P) (n : ℕ∞ω) :
    ContDiff ℂ n (fun p : ℂ × ℂ => d.G p.1 p.2) := by
  have he (s t : ℂ) : d.G s t =
      t^3*(t-1)^3*(t+1)*s^4 -
      (((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)*t^3*(t-1)^2*(t+1) -
        ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)*t^2*(t-1)^3*(t+1))*s^3 +
      (t*(t-1)*d.N2 t)*s^2 - d.N3 t*s + d.N4 t := by
    simp only [AlgebraicData.G,AlgebraicData.GPolynomial,Polynomial.eval_add,
      Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  have hf : (fun p : ℂ × ℂ => d.G p.1 p.2) = (fun p : ℂ × ℂ =>
      p.2^3*(p.2-1)^3*(p.2+1)*p.1^4 -
      (((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)*p.2^3*(p.2-1)^2*(p.2+1) -
        ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)*p.2^2*(p.2-1)^3*(p.2+1))*p.1^3 +
      (p.2*(p.2-1)*d.N2 p.2)*p.1^2 - d.N3 p.2*p.1 + d.N4 p.2) := by
    funext p
    exact he p.1 p.2
  rw [hf]
  unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4
  fun_prop

theorem AlgebraicData.G_fst_deriv {P : Parameters} (d : AlgebraicData P) (r t : ℂ) :
    deriv (fun u => d.G u t) r=d.Gy r t := by
  exact ((d.GPolynomial t).hasDerivAt r).deriv

theorem AlgebraicData.Gy_fst_deriv {P : Parameters} (d : AlgebraicData P) (r t : ℂ) :
    deriv (fun u => d.Gy u t) r=d.Gyy r t := by
  exact ((d.GPolynomial t).derivative.hasDerivAt r).deriv

theorem AlgebraicData.G_chain {P : Parameters} (d : AlgebraicData P)
    {f : ℂ → ℂ} {v x : ℂ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun z => d.G (f z) z) (d.Gy (f x) x*v+d.Gt (f x) x) x := by
  have hG : DifferentiableAt ℂ (fun p : ℂ × ℂ => d.G p.1 p.2) (f x,x) :=
    (d.contDiff_G 1).differentiable (by norm_num) (f x,x)
  have hd := hasDerivAt_bivariate hG hf
  change HasDerivAt (fun z => d.G (f z) z)
    (deriv (fun u => d.G u x) (f x)*v+deriv (fun u => d.G (f x) u) x) x at hd
  rw [d.G_fst_deriv] at hd
  exact hd

#print axioms AlgebraicData.G_chain
end CatalanCore.Uniform.Root.G239.Curve