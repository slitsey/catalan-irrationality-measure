module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Liouville

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open InnerProductSpace MeasureTheory Metric Set Filter Topology

/-- The complement of the real line is dense in the complex plane. -/
theorem dense_nonreal : Dense {z : ℂ | z.im ≠ 0} := by
  intro z
  rcases le_total 0 z.im with hz | hz
  · have hu : z ∈ closure {y : ℂ | 0 < y.im} := by
      simpa only [Complex.closure_setOfPred_lt_im, mem_setOf_eq] using hz
    exact closure_mono (fun _ hy => ne_of_gt hy) hu
  · have hl : z ∈ closure {y : ℂ | y.im < 0} := by
      simpa only [Complex.closure_setOfPred_im_lt, mem_setOf_eq] using hz
    exact closure_mono (fun _ hy => ne_of_lt hy) hl

/-- Local analytic norms defined off the real line have a canonical extension
which is the same analytic norm in a full neighbourhood. -/
theorem limUnder_locally_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {u : ℂ → ℝ} {x : ℂ}
    (h : ∃ f : ℂ → E, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, y.im ≠ 0 → u y = ‖f y‖) :
    ∃ f : ℂ → E, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, limUnder (𝓝[{z : ℂ | z.im ≠ 0}] y) u = ‖f y‖ := by
  obtain ⟨f, hf, hfu⟩ := h
  refine ⟨f, hf, ?_⟩
  filter_upwards [hf.eventually_analyticAt, eventually_eventually_nhds.mpr hfu] with y hfy hyeq
  haveI : NeBot (𝓝[{z : ℂ | z.im ≠ 0}] y) := mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal y)
  have heq : u =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] y] (fun z => ‖f z‖) :=
    eventually_nhdsWithin_iff.mpr hyeq
  have ht : Tendsto u (𝓝[{z : ℂ | z.im ≠ 0}] y) (𝓝 ‖f y‖) :=
    (hfy.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  exact ht.limUnder_eq

/-- At nonreal points the canonical extension agrees with continuous data. -/
theorem limUnder_nonreal_eq {u : ℂ → ℝ} {z : ℂ}
    (hz : z.im ≠ 0) (hu : ContinuousAt u z) :
    limUnder (𝓝[{y : ℂ | y.im ≠ 0}] z) u = u z := by
  haveI : NeBot (𝓝[{y : ℂ | y.im ≠ 0}] z) := mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal z)
  exact (hu.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

