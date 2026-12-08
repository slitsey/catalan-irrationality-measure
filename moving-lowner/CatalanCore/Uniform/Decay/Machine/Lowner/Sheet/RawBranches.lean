module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointAnchor
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhaseJump

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem rawBranch_projection {ξ η : ℝ} (hη : η ≠ 0) (z : ℂ) :
    projection ξ η (rawBranch ξ η z) = z :=
  projection_inverseSheet hη (discriminant_square (sqrt_square _))

theorem rawBranch_upper {ξ η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 0 < z.im) :
    0 < (rawBranch ξ η z).im :=
  inverseSheet_upper hη hz (discriminant_square (sqrt_square _))

theorem sheet_eq_raw_or_deck (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {z : ℂ} (hz : z ∉ L.range) (hi : 0 < z.im) :
    sheet L ξ η J z = rawBranch ξ η z ∨ sheet L ξ η J z = deck (rawBranch ξ η z) :=
  projection_fiber hη.ne' (sheet_upper L hη ha hJ hz hi) (rawBranch_upper hη hi)
    ((sheet_projection L hη.ne' ha hJ hz).trans (rawBranch_projection hη.ne' z).symm)

theorem rawBranch_tendsto_real {ξ η : ℝ} (hη : 0 < η) (x : ℝ) :
    Tendsto (rawBranch ξ η) (𝓝[upper] (x : ℂ)) (𝓝[upper] (rawRealSheet ξ η x)) := by
  have hs : (x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr; right; simpa using neg_ne_zero.mpr hη.ne'
  have ht : (x : ℂ) - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr; right; simpa using hη.ne'
  have hc : Tendsto (rawBranch ξ η) (𝓝[upper] (x : ℂ)) (𝓝 (rawRealSheet ξ η x)) := by
    simpa only [rawBranch_real ξ hη x] using
      (rawBranch_differentiableAt ξ η hs ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact rawBranch_upper hη hz

theorem deck_tendsto_real {x : ℝ} (hx : x ≠ 0) :
    Tendsto deck (𝓝[upper] (x : ℂ)) (𝓝[upper] (deck (x : ℂ))) := by
  have hc : ContinuousAt deck (x : ℂ) :=
    ((continuousAt_id.inv₀ (by change (x : ℂ) ≠ 0; exact_mod_cast hx)).neg)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact deck_mem_upper hw

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_eq_raw_or_deck
