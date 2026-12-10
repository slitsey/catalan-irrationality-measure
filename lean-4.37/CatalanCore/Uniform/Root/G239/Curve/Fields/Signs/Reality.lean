module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.NodeDerivatives
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Reflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open scoped ComplexConjugate ContDiff

 theorem deriv_im_zero_of_real_germ {f : ℂ → ℂ} {x : ℝ} (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ t : ℝ in 𝓝 x, (f t).im=0) : (deriv f (x : ℂ)).im=0 := by
  have hrc : ∀ᶠ t : ℝ in 𝓝 x, conj (f t)=f t := hr.mono (fun t ht => by
    apply Complex.ext <;> simp [ht])
  have hh := (real_analytic_germ_conj hf hrc).deriv_eq
  rw [deriv_conj_conj] at hh
  have hi := congrArg Complex.im hh
  simp only [Function.comp_def,conj_ofReal,conj_im] at hi
  linarith

 theorem polynomial_eval_im_zero {p : ℂ[X]} (hp : p.map (starRingEnd ℂ)=p) (x : ℝ) :
    (p.eval (x : ℂ)).im=0 := by
  have he := Polynomial.eval_map_apply (p := p) (f := starRingEnd ℂ) (x : ℂ)
  rw [hp,conj_ofReal] at he
  have hi := congrArg Complex.im he
  simp only [conj_im] at hi
  linarith

 theorem AlgebraicData.map_GPolynomial_conj {P : Parameters} (d : AlgebraicData P) (t : ℝ) :
    (d.GPolynomial t).map (starRingEnd ℂ)=d.GPolynomial t := by
  simp [AlgebraicData.GPolynomial,AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,Complex.conj_ofNat]

 theorem AlgebraicData.G_im_zero {P : Parameters} (d : AlgebraicData P) (r t : ℝ) :
    (d.G r t).im=0 := polynomial_eval_im_zero (d.map_GPolynomial_conj t) r

 theorem AlgebraicData.Gy_im_zero {P : Parameters} (d : AlgebraicData P) (r t : ℝ) :
    (d.Gy r t).im=0 := by
  apply polynomial_eval_im_zero
  rw [← Polynomial.derivative_map,d.map_GPolynomial_conj]

 theorem AlgebraicData.Gyy_im_zero {P : Parameters} (d : AlgebraicData P) (r t : ℝ) :
    (d.Gyy r t).im=0 := by
  apply polynomial_eval_im_zero
  rw [← Polynomial.derivative_map,← Polynomial.derivative_map,d.map_GPolynomial_conj]

 theorem bivariate_analytic_snd {H : ℂ × ℂ → ℂ} (h : ContDiff ℂ ω H) (r t : ℂ) :
    AnalyticAt ℂ (fun z => H (r,z)) t := by
  have hc := h.comp ((contDiff_const (c := r)).prodMk contDiff_id)
  simpa only [Function.comp_def,id_eq] using (hc.contDiffAt (x := t)).analyticAt

 theorem AlgebraicData.Gt_im_zero {P : Parameters} (d : AlgebraicData P) (r t : ℝ) :
    (d.Gt r t).im=0 := by
  exact deriv_im_zero_of_real_germ (bivariate_analytic_snd (d.contDiff_G ω) r t)
    (Filter.Eventually.of_forall (d.G_im_zero r))

 theorem AlgebraicData.Gyt_im_zero {P : Parameters} (d : AlgebraicData P) (r t : ℝ) :
    (d.Gyt r t).im=0 := by
  exact deriv_im_zero_of_real_germ (bivariate_analytic_snd (d.contDiff_Gy ω) r t)
    (Filter.Eventually.of_forall (d.Gy_im_zero r))

 theorem AlgebraicData.Gtt_im_zero {P : Parameters} (d : AlgebraicData P) (r t : ℝ) :
    (d.Gtt r t).im=0 := by
  exact deriv_im_zero_of_real_germ (bivariate_analytic_snd (d.contDiff_Gt ω) r t)
    (Filter.Eventually.of_forall (d.Gt_im_zero r))

#print axioms AlgebraicData.Gtt_im_zero
end CatalanCore.Uniform.Root.G239.Curve
