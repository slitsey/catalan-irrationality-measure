module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.OffReal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Metric Function

/-- A continuous norm bound on the nonreal points holds on the entire open set. -/
theorem norm_bound_of_nonreal {E : Type*} [NormedAddCommGroup E] {U : Set ℂ}
    (hU : IsOpen U) {f : ℂ → E} (hf : ContinuousOn f U) {B : ℝ}
    (hb : ∀ z ∈ U, z.im ≠ 0 → ‖f z‖ ≤ B) {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ B := by
  haveI : NeBot (𝓝[{w : ℂ | w.im ≠ 0}] z) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal z)
  have ht := ((hf z hz).continuousAt (hU.mem_nhds hz)).norm.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[{w : ℂ | w.im ≠ 0}] z ≤ 𝓝 z)
  apply le_of_tendsto ht
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw him
  exact hb w hw him

/-- A bounded quotient known first off the real line has a removable marked point. -/
theorem bounded_off_real_extension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U)
    {e : ℂ} (he : e ∈ U) {f : ℂ → E} (hf : DifferentiableOn ℂ f (U \ {e}))
    (hb : ∃ B : ℝ, ∀ᶠ z in 𝓝 e, z.im ≠ 0 → ‖f z‖ ≤ B) :
    ∃ F : ℂ → E, DifferentiableOn ℂ F U ∧ ∀ z, z ≠ e → F z = f z := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hB
  let S : Set ℂ := U ∩ ball e r
  have hS : S ∈ 𝓝 e := inter_mem (hU.mem_nhds he) (ball_mem_nhds e hr)
  have hSo : IsOpen S := hU.inter isOpen_ball
  have hW : IsOpen (S \ {e}) := hSo.sdiff isClosed_singleton
  have hsub : S \ {e} ⊆ U \ {e} := fun _ hz => ⟨hz.1.1, hz.2⟩
  have hbound : ∀ z ∈ S \ {e}, ‖f z‖ ≤ B := by
    intro z hz
    apply norm_bound_of_nonreal hW (hf.continuousOn.mono hsub) (z := z) (hz := hz)
    intro w hw him
    exact hball hw.1.2 him
  have hBdd : BddAbove ((norm ∘ f) '' (S \ {e})) := by
    refine ⟨B, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact hbound z hz
  let F : ℂ → E := update f e (limUnder (𝓝[≠] e) f)
  have hFS : DifferentiableOn ℂ F S :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hS (hf.mono hsub) hBdd
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    by_cases hze : z = e
    · subst z
      exact (hFS.differentiableAt hS).differentiableWithinAt
    · have hn : U \ {e} ∈ 𝓝 z := (hU.sdiff isClosed_singleton).mem_nhds ⟨hz, hze⟩
      have ha : AnalyticAt ℂ f z := hf.analyticAt hn
      have heq : F =ᶠ[𝓝 z] f := by
        filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hze] with w hw
        exact update_of_ne hw _ _
      exact (ha.congr heq.symm).differentiableAt.differentiableWithinAt
  · intro z hze
    exact update_of_ne hze _ _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
