module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric

theorem analytic_reflection_germ {f : ℂ → ℂ} {e : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ)) :
    AnalyticAt ℂ (fun z => star (f (star z))) (e : ℂ) := by
  obtain ⟨r, hr, hball⟩ := hf.exists_ball_analyticOnNhd
  apply analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds (e : ℂ) hr] with z hz
  have hs : star z ∈ ball (e : ℂ) r := by
    rw [mem_ball, dist_eq_norm]
    have he : star z - (e : ℂ) = star (z - e) := by simp
    rw [he, norm_star]
    simpa only [mem_ball, dist_eq_norm] using hz
  have hd := (hball (star z) hs).differentiableAt.star_star
  simpa only [star_star, Function.comp_def] using hd

theorem real_trace_reflection {f : ℂ → ℂ} {e : ℝ} {S : Set ℝ}
    [NeBot (𝓝[S] e)] (hf : AnalyticAt ℂ f (e : ℂ))
    (hS : ∀ x ∈ S, x ≠ e)
    (hreal : ∀ᶠ x : ℝ in 𝓝[S] e, star (f x) = f x) :
    ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z) := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[S] e) (𝓝[≠] (e : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_injective.ne (hS x hx)
  have hfreq : ∃ᶠ z in 𝓝[≠] (e : ℂ), f z = star (f (star z)) := by
    apply ht.frequently
    exact (hreal.mono fun x hx => by simpa using hx.symm).frequently
  have heq := (hf.frequently_eq_iff_eventually_eq (analytic_reflection_germ hf)).mp hfreq
  filter_upwards [heq] with z hz
  simpa only [star_star] using (congrArg star hz).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
