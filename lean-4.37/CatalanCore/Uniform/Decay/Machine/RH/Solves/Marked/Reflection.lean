module

public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set

/-- Reflection of an analytic germ at a real point remains complex analytic. -/
theorem reflected_germ_analytic {f : ℂ → ℂ} {e : ℝ} (hf : AnalyticAt ℂ f (e : ℂ)) :
    AnalyticAt ℂ (fun z => star (f (star z))) (e : ℂ) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have ht : Tendsto (star : ℂ → ℂ) (𝓝 (e : ℂ)) (𝓝 (e : ℂ)) := by
    simpa using continuous_star.tendsto (e : ℂ)
  filter_upwards [ht.eventually hf.eventually_analyticAt] with z hz
  simpa [Function.comp_def, Complex.star_def] using hz.differentiableAt.conj_conj

/-- Equality on a real germ determines a complex analytic germ. -/
theorem analytic_germs_eq_of_real {f g : ℂ → ℂ} {e : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ)) (hg : AnalyticAt ℂ g (e : ℂ))
    (hreal : ∀ᶠ x : ℝ in 𝓝 e, f (x : ℂ) = g (x : ℂ)) :
    f =ᶠ[𝓝 (e : ℂ)] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] e) (𝓝[≠] (e : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x ≠ e at hx
    change (x : ℂ) ≠ (e : ℂ)
    exact fun h => hx (Complex.ofReal_injective h)
  exact ht.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently

/-- A constant reflection relation on the real trace holds throughout a complex germ. -/
theorem phase_reflection_relation {f g : ℂ → ℂ} {e : ℝ} {c : ℂ}
    (hf : AnalyticAt ℂ f (e : ℂ)) (hg : AnalyticAt ℂ g (e : ℂ))
    (hreal : ∀ᶠ x : ℝ in 𝓝 e, f (x : ℂ) = star (g (x : ℂ)) + c) :
    ∀ᶠ z in 𝓝 (e : ℂ), f z = star (g (star z)) + c := by
  apply analytic_germs_eq_of_real hf ((reflected_germ_analytic hg).add analyticAt_const)
  simpa using hreal

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
