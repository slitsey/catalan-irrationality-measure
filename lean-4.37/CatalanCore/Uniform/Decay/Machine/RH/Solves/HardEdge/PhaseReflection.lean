module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.LeftTrace

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

theorem imaginary_center_of_trace {f : ℂ → ℂ} {e c : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ))
    (ht : ∀ᶠ x : ℝ in 𝓝[<] e, (f x).im = c) : (f e).im = c := by
  have hc : ContinuousAt (fun x : ℝ => (f x).im) e :=
    Complex.continuous_im.continuousAt.comp (hf.continuousAt.comp Complex.continuous_ofReal.continuousAt)
  exact tendsto_nhds_unique hc.continuousWithinAt.tendsto
    (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ht))

theorem reflection_of_fixed_imaginary_trace {f : ℂ → ℂ} {e c : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ)) (ht : ∀ᶠ x : ℝ in 𝓝[<] e, (f x).im = c) :
    ∀ᶠ z in 𝓝 (e : ℂ), f (star z) - f e = star (f z - f e) := by
  have he := imaginary_center_of_trace hf ht
  exact reflection_of_constant_imaginary_trace hf (ht.mono fun _ hx => hx.trans he.symm)

noncomputable def CurveData.regularPhase {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (z : ℂ) : ℂ := (X.S₀ z + X.A z) / 2

/-- The three analytic phase gauges are reflected after their center values are removed. -/
theorem CurveData.phase_reflection {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ),
      X.regularPhase (star z) - X.regularPhase (-1) = star (X.regularPhase z - X.regularPhase (-1)) ∧
      X.S₁ (star z) - X.S₁ (-1) = star (X.S₁ z - X.S₁ (-1)) ∧
      X.S₃ (star z) - X.S₃ (-1) = star (X.S₃ z - X.S₃ (-1)) := by
  obtain ⟨hA, hH, hf, hS0, hS1, hS3⟩ := X.analytic (-1) X.center
  have hG : AnalyticAt ℂ X.regularPhase ((-1 : ℝ) : ℂ) := by
    have hh : AnalyticAt ℂ X.regularPhase (-1) := (hS0.fun_add hA).div_const
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hh
  have hGtrace : ∀ᶠ x : ℝ in 𝓝[<] (-1), (X.regularPhase x).im = (Real.pi + (X.A (-1)).im) / 2 := by
    filter_upwards [X.gauge_imaginary_trace, nhdsWithin_le_nhds X.regular_imaginary_trace] with x hs ha
    dsimp [regularPhase]
    simp [Complex.div_im, Complex.add_im, hs.1, ha]
  have h1 : AnalyticAt ℂ X.S₁ ((-1 : ℝ) : ℂ) := by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hS1
  have h3 : AnalyticAt ℂ X.S₃ ((-1 : ℝ) : ℂ) := by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hS3
  have hg := reflection_of_fixed_imaginary_trace hG hGtrace
  have h1r := reflection_of_fixed_imaginary_trace h1 (X.gauge_imaginary_trace.mono fun _ hx => hx.2.1)
  have h3r := reflection_of_fixed_imaginary_trace h3 (X.gauge_imaginary_trace.mono fun _ hx => hx.2.2)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hg h1r h3r
  filter_upwards [hg, h1r, h3r] with z hz h1z h3z
  exact ⟨hz, h1z, h3z⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
