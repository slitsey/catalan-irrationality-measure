module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Selection

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

theorem upper_nhds_real_neBot (r : ℝ) : NeBot (𝓝[upper] (r : ℂ)) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  simp [upper, Complex.closure_setOfPred_lt_im]

/-- Oddness of the interior potential passes to its continuous real trace. -/
theorem boundary_odd_of_limits {W : ℂ → ℂ} {boundary : ℝ → ℂ}
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (ht : ∀ r : ℝ, r ≠ 0 → Tendsto W (𝓝[upper] (r : ℂ)) (𝓝 (boundary r)))
    {r : ℝ} (hr : r ≠ 0) : boundary (-r⁻¹) = -boundary r := by
  haveI := upper_nhds_real_neBot r
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hc : ContinuousAt deck (r : ℂ) := by
    change ContinuousAt (fun w : ℂ => -w⁻¹) (r : ℂ)
    fun_prop (disch := assumption)
  have hd : Tendsto deck (𝓝[upper] (r : ℂ)) (𝓝[upper] ((-r⁻¹ : ℝ) : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [deck, ← Complex.ofReal_inv, ← Complex.ofReal_neg] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact deck_mem_upper hw
  have hleft := (ht (-r⁻¹) (neg_ne_zero.mpr (inv_ne_zero hr))).comp hd
  have he : (fun w => -W w) =ᶠ[𝓝[upper] (r : ℂ)] (fun w => W (deck w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hodd w hw).symm
  exact tendsto_nhds_unique hleft (((ht r hr).neg).congr' he)

/-- A local analytic extension has the value fixed by the continuous boundary trace. -/
theorem boundary_eq_extension {W K : ℂ → ℂ} {boundary : ℝ → ℂ} (j : ℝ) (hj : j ≠ 0)
    (hK : AnalyticAt ℂ K (j : ℂ)) (he : K =ᶠ[𝓝[upper] (j : ℂ)] W)
    (ht : Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 (boundary j))) : K j = boundary j := by
  haveI := upper_nhds_real_neBot j
  exact tendsto_nhds_unique ((hK.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he) ht

#print axioms boundary_odd_of_limits
#print axioms boundary_eq_extension

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
