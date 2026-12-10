module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveData
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Reflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric CatalanMeasure.Parametric

/-- A holomorphic derivative real on a real neighborhood makes the imaginary trace constant. -/
theorem imaginary_trace_of_real_derivative {f : ℂ → ℂ} {e : ℝ}
    (hd : ∀ᶠ x : ℝ in 𝓝 e, ∃ d : ℂ, HasDerivAt f d (x : ℂ) ∧ d.im = 0) :
    ∀ᶠ x : ℝ in 𝓝 e, (f x).im = (f e).im := by
  have hreal : ∀ᶠ x : ℝ in 𝓝 e, HasDerivAt (fun y : ℝ => (f y).im) 0 x := by
    filter_upwards [hd] with x hx
    obtain ⟨d, hfd, hdi⟩ := hx
    have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hfd.comp_ofReal
    have hh' : HasDerivAt (fun y : ℝ => (f y).im) d.im x := by convert! hh using 1
    simpa only [hdi] using hh'
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hreal
  filter_upwards [ball_mem_nhds e hr] with x hx
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball e r).isPreconnected
    (fun y hy => (hball hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hball hy).deriv) hx (mem_ball_self hr)

theorem reflection_of_constant_imaginary_trace {f : ℂ → ℂ} {e : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ))
    (htrace : ∀ᶠ x : ℝ in 𝓝[<] e, (f x).im = (f e).im) :
    ∀ᶠ z in 𝓝 (e : ℂ), f (star z) - f e = star (f z - f e) := by
  have hreal : ∀ᶠ x : ℝ in 𝓝[<] e, star (f x - f e) = f x - f e := by
    filter_upwards [htrace] with x hx
    apply Complex.ext <;> simp [Complex.star_def, Complex.sub_im, hx]
  exact SimpleEnd.real_trace_reflection (hf.sub analyticAt_const) (fun x hx => ne_of_lt hx) hreal

theorem ofReal_tendsto_neg_one :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 (-1 : ℝ)) (𝓝 (-1 : ℂ)) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using Complex.continuous_ofReal.tendsto (-1 : ℝ)

theorem CurveData.regular_imaginary_trace {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) : ∀ᶠ x : ℝ in 𝓝 (-1), (X.A x).im = (X.A (-1)).im := by
  have hd : ∀ᶠ x : ℝ in 𝓝 (-1), ∃ d : ℂ, HasDerivAt X.A d (x : ℂ) ∧ d.im = 0 := by
    have hU : ∀ᶠ x : ℝ in 𝓝 (-1), (x : ℂ) ∈ X.U :=
      ofReal_tendsto_neg_one.eventually (X.open_set.mem_nhds X.center)
    filter_upwards [hU] with x hx
    refine ⟨regularCorrection P x, X.regular_derivative x hx, ?_⟩
    simp [regularCorrection, Complex.div_im, Complex.sub_im]
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
    imaginary_trace_of_real_derivative (e := (-1 : ℝ)) hd
end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
