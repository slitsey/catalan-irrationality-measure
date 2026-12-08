module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Deck

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

variable {d : Data}

theorem BandCertificate.interior_zero_exclusion (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands)
    (hband : ∀ x ∈ Icc iv.1 iv.2, rawTrace d W x = 0)
    {x : ℝ} (hx : x ∈ Ioo iv.1 iv.2) :
    ∀ᶠ w in 𝓝[upper] (rawLift d x : ℂ), (W w).re ≠ 0 := by
  have hΔ := c.negative_inside h hiv hx
  have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
  have hs := (rawPhase_band d h hΘ.continuousOn hexp hE hΔ).2
  have hn : (rawPhase d Θ x).im ≠ 0 := by
    intro hz
    rw [hz,Real.sin_zero] at hs
    exact hs rfl
  have hxU := c.closed_uncharged h hu hiv (Ioo_subset_Icc_self hx)
  have hj := rawLift_pos d h.η_pos x
  have hJ := rawLift_projection d h.η_pos x
  have hreal : ∀ᶠ y : ℝ in 𝓝 (rawLift d x), realTrace W y = 0 := by
    have hbase : ∀ᶠ y : ℝ in 𝓝 (rawLift d x), d.realProjection y ∈ Ioo iv.1 iv.2 :=
      (realProjection_continuousAt d hj.ne').eventually (by rw [hJ]; exact Ioo_mem_nhds hx.1 hx.2)
    have hpos : ∀ᶠ y : ℝ in 𝓝 (rawLift d x), 0 < y := Ioi_mem_nhds hj
    filter_upwards [hbase,hpos] with y hy hyp
    rw [realTrace_eq_rawTrace_pos d h.η_pos W hyp]
    exact hband _ (Ioo_subset_Icc_self hy)
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · exact wrong_negative_phase_zero_exclusion d h hu hΘ hW hexp hder hj.ne'
      (by simpa only [hJ] using hxU.1) (by simpa only [hJ] using hxU.2.1)
      (by simpa only [hJ] using hxU.2.2) hneg (hreal.mono fun y hy => hy ▸ le_rfl)
  · exact wrong_positive_phase_zero_exclusion d h hu hΘ hW hexp hder hj.ne'
      (by simpa only [hJ] using hxU.1) (by simpa only [hJ] using hxU.2.1)
      (by simpa only [hJ] using hxU.2.2) hpos (hreal.mono fun y hy => hy ▸ le_rfl)

theorem real_lift_cases (d : Data) (hη : 0 < d.η) {j : ℝ} (hj : j ≠ 0) :
    j = rawLift d (d.realProjection j) ∨ j = -(rawLift d (d.realProjection j))⁻¹ := by
  by_cases hp : 0 < j
  · exact Or.inl (rawLift_realProjection d hη hp).symm
  · have hn : j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hj
    have hq : 0 < -j⁻¹ := by
      have hh := inv_pos.mpr (neg_pos.mpr hn)
      simpa only [inv_neg] using hh
    have he := rawLift_realProjection d hη hq
    rw [realProjection_deck] at he
    right
    rw [he]
    simp only [inv_neg,inv_inv,neg_neg]

theorem not_cluster_of_raw_zero_exclusion (d : Data) (hη : 0 < d.η) {W : ℂ → ℂ}
    (ho : ∀ w ∈ upper, W (deck w) = -W w) {j : ℝ} (hj : j ≠ 0)
    (he : ∀ᶠ w in 𝓝[upper] (rawLift d (d.realProjection j) : ℂ), (W w).re ≠ 0) :
    ¬ MapClusterPt ((j : ℂ) : OnePoint ℂ) (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed := by
  rcases real_lift_cases d hη hj with hh | hh
  · have hn := not_sphere_cluster_of_upper_zero_exclusion he
    simpa only [← hh] using hn
  · have hn := not_sphere_cluster_of_upper_zero_exclusion
      (zero_exclusion_deck (rawLift_pos d hη _).ne' ho he)
    simpa only [← hh] using hn

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
