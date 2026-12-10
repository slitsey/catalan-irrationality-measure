module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.WrongEndpoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.BoundaryOdd

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem deck_tendsto_upper_real {j : ℝ} (hj : j ≠ 0) :
    Tendsto deck (𝓝[upper] (j : ℂ)) (𝓝[upper] ((-j⁻¹ : ℝ) : ℂ)) := by
  have hjc : (j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
  have hc : ContinuousAt deck (j : ℂ) := by
    change ContinuousAt (fun w : ℂ => -w⁻¹) (j : ℂ)
    fun_prop (disch := assumption)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [deck,← Complex.ofReal_inv,← Complex.ofReal_neg] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := upper))
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact deck_mem_upper hw

theorem zero_exclusion_deck {W : ℂ → ℂ} {j : ℝ} (hj : j ≠ 0)
    (ho : ∀ w ∈ upper, W (deck w) = -W w)
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), (W w).re ≠ 0) :
    ∀ᶠ w in 𝓝[upper] ((-j⁻¹ : ℝ) : ℂ), (W w).re ≠ 0 := by
  have hj' : -j⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hj)
  have ht := deck_tendsto_upper_real hj'
  simp only [inv_neg,inv_inv,neg_neg] at ht
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with w hw hwu
  rw [ho w hwu,Complex.neg_re] at hw
  exact neg_ne_zero.mp hw

theorem realProjection_deck (d : Data) (j : ℝ) : d.realProjection (-j⁻¹) = d.realProjection j := by
  simp only [Data.realProjection,inv_neg,inv_inv]
  ring

theorem boundaryTrace_signed (d : Data) (hη : 0 < d.η) {W : ℂ → ℂ}
    (ho : ∀ w ∈ upper, W (deck w) = -W w)
    (ht : ∀ j : ℝ, j ≠ 0 → Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 (boundaryTrace W j)))
    {j : ℝ} (hj : j ≠ 0) :
    boundaryTrace W j = if 0 < j then rawPhase d W (d.realProjection j)
      else -rawPhase d W (d.realProjection j) := by
  by_cases hp : 0 < j
  · rw [if_pos hp]
    change boundaryTrace W j = boundaryTrace W (rawLift d (d.realProjection j))
    rw [rawLift_realProjection d hη hp]
  · have hn : j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hj
    have hq : 0 < -j⁻¹ := by
      have hh := inv_pos.mpr (neg_pos.mpr hn)
      simpa only [inv_neg] using hh
    have he := boundary_odd_of_limits ho ht (neg_ne_zero.mpr (inv_ne_zero hj))
    simp only [inv_neg,inv_inv,neg_neg] at he
    rw [if_neg hp,he]
    have heq : rawLift d (d.realProjection (-j⁻¹)) = -j⁻¹ := rawLift_realProjection d hη hq
    rw [realProjection_deck] at heq
    change -boundaryTrace W (-j⁻¹) = -boundaryTrace W (rawLift d (d.realProjection j))
    rw [heq]

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
