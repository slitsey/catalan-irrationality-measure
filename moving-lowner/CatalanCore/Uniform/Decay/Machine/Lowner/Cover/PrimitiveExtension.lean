module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.EndLocal

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter Metric
open scoped Topology

/-- Analytic continuation of the differential across a real boundary point gives analytic
continuation of its upper primitive. The additive constant is recovered inside the upper side. -/
theorem extend_primitive_across_real {W F : ℂ → ℂ} (j : ℝ)
    (hW : DifferentiableOn ℂ W upper) (hF : AnalyticAt ℂ F (j : ℂ))
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), deriv W w = F w) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (j : ℂ) ∧ K =ᶠ[𝓝[upper] (j : ℂ)] W := by
  have hloc := hF.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have hd : DifferentiableOn ℂ F (ball (j : ℂ) r) :=
    fun w hw => ((hball (mem_ball.mp hw)).1.differentiableAt).differentiableWithinAt
  obtain ⟨L, hL⟩ := hd.isExactOn_ball
  let S : Set ℂ := ball (j : ℂ) r ∩ upper
  have hsub : ∀ w ∈ S, HasDerivAt (fun v => W v - L v) 0 w := by
    intro w hw
    have hh := ((hW.differentiableAt (upper_open.mem_nhds hw.2)).hasDerivAt).sub (hL w hw.1)
    simpa only [(hball (mem_ball.mp hw.1)).2 hw.2, sub_self, Pi.sub_def] using hh
  have hsubd : DifferentiableOn ℂ (fun v => W v - L v) S :=
    fun w hw => (hsub w hw).differentiableAt.differentiableWithinAt
  have hsubzero : S.EqOn (deriv (fun v => W v - L v)) 0 := fun w hw => (hsub w hw).deriv
  obtain ⟨c, hc⟩ := (isOpen_ball.inter upper_open).exists_is_const_of_deriv_eq_zero
    ((convex_ball _ _).inter upper_convex).isPreconnected hsubd hsubzero
  refine ⟨fun w => L w + c, ?_, ?_⟩
  · have hLd : DifferentiableOn ℂ L (ball (j : ℂ) r) :=
      fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
    exact (hLd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))).add analyticAt_const
  · have hb : ∀ᶠ w in 𝓝 (j : ℂ), w ∈ ball (j : ℂ) r := isOpen_ball.mem_nhds (mem_ball_self hr)
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hwb hwu
    have hh := hc w ⟨hwb, hwu⟩
    linear_combination -hh

#print axioms extend_primitive_across_real

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
