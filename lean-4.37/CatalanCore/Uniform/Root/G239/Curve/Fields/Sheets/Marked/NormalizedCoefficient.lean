module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Nonzero
public import CatalanCore.Uniform.Root.G239.Curve.LocalPolynomials
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem polynomial_pair_coefficient_nonzero {F : ℂ → ℂ[X]} {A B : ℂ → ℂ} {a : ℝ}
    (hA : AnalyticAt ℂ A (a : ℂ)) (hB : AnalyticAt ℂ B (a : ℂ))
    (hH : DifferentiableAt ℂ (fun p : ℂ × ℂ => (F p.2).eval p.1) (A a,(a : ℂ)))
    (hFy : (F a).derivative.eval (A a)=0)
    (hFt : deriv (fun z => (F z).eval (A a)) (a : ℂ) ≠ 0)
    (he : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ),
      (F z).eval (A z+B z*Complex.sqrt (z-a))=0) : B a ≠ 0 := by
  intro hB0
  have hd := hA.differentiableAt.hasDerivAt.fun_add
    (vanishing_times_sqrt_hasDerivAt hB.differentiableAt.hasDerivAt hB0)
  have hc := hasDerivAt_bivariate (by simpa only [hB0,zero_mul,add_zero] using hH) hd
  have hy : deriv (fun u => (F a).eval u) (A a)=0 := by rw [Polynomial.deriv]; exact hFy
  simp only [hB0,zero_mul,add_zero,hy,zero_add] at hc
  exact hFt (derivative_zero_of_upper_zero hc he)

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem reciprocal_polynomial_analytic {P : Parameters} (d : AlgebraicData P) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => (d.reciprocalPolynomial q.2).eval q.1) p := by
  simp only [AlgebraicData.reciprocalPolynomial,AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  fun_prop

#print axioms polynomial_pair_coefficient_nonzero
#print axioms reciprocal_polynomial_analytic
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked