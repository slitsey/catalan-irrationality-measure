module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Reflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex
open scoped ComplexConjugate

 theorem upperReflection_differentiableAt_exterior {f : ℂ → ℂ} {R : ℝ}
    (hf : ∀ z : ℂ, R < ‖z‖ → 0 < z.im → DifferentiableAt ℂ f z)
    (hg : ∀ x : ℝ, R < ‖(x : ℂ)‖ → ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧
      ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 ≤ z.im → f z=F z)
    (hr : ∀ x : ℝ, R < ‖(x : ℂ)‖ → conj (f x)=f x)
    {z : ℂ} (hz : R < ‖z‖) : DifferentiableAt ℂ (upperReflection f) z := by
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · have hcz : 0 < (conj z).im := by simp only [conj_im]; linarith
    have hcn : R < ‖conj z‖ := by simpa only [norm_conj] using hz
    have hd : DifferentiableAt ℂ (conj ∘ f ∘ conj) z := by
      simpa only [conj_conj] using (hf (conj z) hcn hcz).conj_conj
    apply hd.congr_of_eventuallyEq
    have hnear : ∀ᶠ w : ℂ in 𝓝 z, w.im<0 :=
      continuous_im.continuousAt.eventually (isOpen_Iio.eventually_mem hn)
    filter_upwards [hnear] with w hw
    simp [upperReflection,not_le.mpr hw,Function.comp_def]
  · have hzeq : z=(z.re : ℂ) := by apply Complex.ext <;> simp [he]
    have hzn : R < ‖(z.re : ℂ)‖ := by rw [← hzeq]; exact hz
    obtain ⟨F,hF,hFg⟩ := hg z.re hzn
    have hnear : ∀ᶠ x : ℝ in 𝓝 z.re, R < ‖(x : ℂ)‖ :=
      (continuous_ofReal.norm).continuousAt.eventually (isOpen_Ioi.eventually_mem hzn)
    have hfr : ∀ᶠ x : ℝ in 𝓝 z.re, conj (f x)=f x := hnear.mono (fun x hx => hr x hx)
    rw [hzeq]
    exact (upperReflection_analyticAt_real hF hFg hfr).differentiableAt
  · apply (hf z hz hp).congr_of_eventuallyEq
    have hnear : ∀ᶠ w : ℂ in 𝓝 z, 0<w.im :=
      continuous_im.continuousAt.eventually (isOpen_Ioi.eventually_mem hp)
    filter_upwards [hnear] with w hw
    simp [upperReflection,hw.le]

#print axioms upperReflection_differentiableAt_exterior
end CatalanCore.Uniform.Root.G239.Curve
