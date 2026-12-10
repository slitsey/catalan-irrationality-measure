module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Puncture

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Metric Function

/-- A subpole estimate known off the real line removes the endpoint of an analytic quotient. -/
theorem subpole_off_real_extension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U)
    {e : ℂ} (he : e ∈ U) {f : ℂ → E} (hf : DifferentiableOn ℂ f (U \ {e}))
    (hb : ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 e, z.im ≠ 0 → ‖(z - e) • f z‖ ≤ ε) :
    ∃ F : ℂ → E, DifferentiableOn ℂ F U ∧ ∀ z, z ≠ e → F z = f z := by
  let H : ℂ → E := fun z => (z - e) • f z
  have hHd : DifferentiableOn ℂ H (U \ {e}) :=
    (differentiableOn_id.sub_const e).smul hf
  have hH0 : H e = 0 := by simp [H]
  have ht : Tendsto H (𝓝[≠] e) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hb (ε / 2) (half_pos hε))
    let W := (U ∩ ball e r) \ {e}
    have hW : IsOpen W := (hU.inter isOpen_ball).sdiff isClosed_singleton
    have hsub : W ⊆ U \ {e} := fun _ hz => ⟨hz.1.1, hz.2⟩
    have hbound : ∀ z ∈ W, ‖H z‖ ≤ ε / 2 := by
      intro z hz
      apply norm_bound_of_nonreal hW (hHd.continuousOn.mono hsub) (hz := hz)
      intro w hw him
      exact hball hw.1.2 him
    have hnear : ∀ᶠ z in 𝓝 e, z ∈ U ∩ ball e r :=
      inter_mem (hU.mem_nhds he) (ball_mem_nhds e hr)
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hze
    rw [dist_zero_right]
    exact (hbound z ⟨hz, hze⟩).trans_lt (by linarith)
  have hHc : ContinuousAt H e := by
    rw [← continuousWithinAt_compl_self]
    simpa only [ContinuousWithinAt, hH0] using ht
  have hHa : DifferentiableOn ℂ H U :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds he)).mp ⟨hHd, hHc⟩
  refine ⟨dslope H e, (Complex.differentiableOn_dslope (hU.mem_nhds he)).mpr hHa, ?_⟩
  intro z hze
  rw [dslope_of_ne _ hze, slope, hH0, vsub_eq_sub, sub_zero]
  dsimp [H]
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hze), one_smul]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
