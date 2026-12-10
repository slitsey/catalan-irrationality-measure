module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcLog

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open scoped Interval

/-- The logarithmic cut correction vanishes at infinity. -/
theorem arcLog_tendsto_zero (L : AnalyticLeg) :
    Tendsto (arcLog L) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := L.isCompact_range.isBounded.exists_norm_le
  have hc : ContinuousOn (fun t : ℝ => deriv L.γ (t : ℂ)) (Icc (0 : ℝ) 1) :=
    L.analyticOnNhd.deriv.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun t ht => L.Icc_subset t ht)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  have hbound {z : ℂ} (hz : max (2 * R) 1 ≤ ‖z‖) : ‖arcLog L z‖ ≤ 2 * M / ‖z‖ := by
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz)
    have hzR : 2 * R ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hh : ∀ t ∈ Ι (0 : ℝ) 1,
        ‖deriv L.γ (t : ℂ) / (L.γ (t : ℂ) - z)‖ ≤ 2 * M / ‖z‖ := by
      intro t ht
      have htI : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨htI.1.le, htI.2⟩
      have hr := hR _ ⟨t, ht', rfl⟩
      have hm := hM _ ⟨t, ht', rfl⟩
      have hfar : ‖z‖ / 2 ≤ ‖L.γ (t : ℂ) - z‖ := by
        have hn := norm_sub_norm_le z (L.γ (t : ℂ))
        rw [norm_sub_rev z] at hn
        linarith
      rw [norm_div]
      calc ‖deriv L.γ (t : ℂ)‖ / ‖L.γ (t : ℂ) - z‖ ≤ ‖deriv L.γ (t : ℂ)‖ / (‖z‖ / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hfar
        _ ≤ M / (‖z‖ / 2) := div_le_div_of_nonneg_right hm (by positivity)
        _ = 2 * M / ‖z‖ := by ring
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hh
    simpa only [arcLog, sub_zero, abs_one, mul_one] using hi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hl : Tendsto (fun z : ℂ => 2 * M / ‖z‖) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ hl
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (max (2 * R) 1))] with z hz
  exact hbound hz

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.arcLog_tendsto_zero
