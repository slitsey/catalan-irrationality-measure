module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.EndpointPhase

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem realTrace_nonpos_near_left (d : Data) (hη : 0 < d.η) {W : ℂ → ℂ}
    {j l r : ℝ} (hj : 0 < j) (hJ : d.realProjection j = l) (hlr : l < r)
    (hband : ∀ x ∈ Icc l r, rawTrace d W x = 0) (hout : ∀ x < l, rawTrace d W x ≤ 0) :
    ∀ᶠ x : ℝ in 𝓝 j, realTrace W x ≤ 0 := by
  have hl : d.realProjection j < r := by rwa [hJ]
  have hless : ∀ᶠ x : ℝ in 𝓝 j, d.realProjection x < r :=
    (realProjection_continuousAt d hj.ne').eventually (Iio_mem_nhds hl)
  have hpos : ∀ᶠ x : ℝ in 𝓝 j, 0 < x := Ioi_mem_nhds hj
  filter_upwards [hless,hpos] with x hx hxp
  rw [realTrace_eq_rawTrace_pos d hη W hxp]
  by_cases hxl : d.realProjection x < l
  · exact hout _ hxl
  · rw [hband _ ⟨le_of_not_gt hxl,hx.le⟩]

theorem realTrace_nonneg_near_right (d : Data) (hη : 0 < d.η) {W : ℂ → ℂ}
    {j l r : ℝ} (hj : 0 < j) (hJ : d.realProjection j = r) (hlr : l < r)
    (hband : ∀ x ∈ Icc l r, rawTrace d W x = 0) (hout : ∀ x > r, 0 ≤ rawTrace d W x) :
    ∀ᶠ x : ℝ in 𝓝 j, 0 ≤ realTrace W x := by
  have hl : l < d.realProjection j := by rwa [hJ]
  have hgreater : ∀ᶠ x : ℝ in 𝓝 j, l < d.realProjection x :=
    (realProjection_continuousAt d hj.ne').eventually (Ioi_mem_nhds hl)
  have hpos : ∀ᶠ x : ℝ in 𝓝 j, 0 < x := Ioi_mem_nhds hj
  filter_upwards [hgreater,hpos] with x hx hxp
  rw [realTrace_eq_rawTrace_pos d hη W hxp]
  by_cases hxr : r < d.realProjection x
  · exact hout _ hxr
  · rw [hband _ ⟨hx.le,le_of_not_gt hxr⟩]

variable {d : Data}

theorem BandCertificate.left_end_excluded (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands)
    (hH : CoverAux.eval d.H (iv.1 : ℂ) ≠ 0) (hc : d.roots.count iv.1 = 1)
    (hband : ∀ x ∈ Icc iv.1 iv.2, rawTrace d W x = 0)
    (hout : ∀ x < iv.1, rawTrace d W x ≤ 0)
    {q : ℝ} (hq : q ∈ Ioo iv.1 iv.2) (hp : 0 < (rawPhase d Θ q).im) :
    ¬ MapClusterPt ((rawLift d iv.1 : ℂ) : OnePoint ℂ)
      (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed := by
  have hphase := c.left_phase_positive h hu hΘ hW hexp hder hiv hH hc hband hout hq hp
  have huL := hu iv.1 (c.endpoint_roots hiv).1
  have hJ := rawLift_projection d h.η_pos iv.1
  have hj := rawLift_pos d h.η_pos iv.1
  exact wrong_positive_phase_excluded d h hu hΘ hW hexp hder hj.ne'
    (by simpa only [hJ] using huL.1) (by simpa only [hJ] using huL.2.1)
    (by simpa only [hJ] using huL.2.2) hphase
    (realTrace_nonpos_near_left d h.η_pos hj hJ (lt_trans hq.1 hq.2) hband hout)

theorem BandCertificate.right_end_excluded (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands)
    (hH : CoverAux.eval d.H (iv.2 : ℂ) ≠ 0) (hc : d.roots.count iv.2 = 1)
    (hband : ∀ x ∈ Icc iv.1 iv.2, rawTrace d W x = 0)
    (hout : ∀ x > iv.2, 0 ≤ rawTrace d W x)
    {q : ℝ} (hq : q ∈ Ioo iv.1 iv.2) (hp : (rawPhase d Θ q).im < 0) :
    ¬ MapClusterPt ((rawLift d iv.2 : ℂ) : OnePoint ℂ)
      (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed := by
  have hphase := c.right_phase_negative h hu hΘ hW hexp hder hiv hH hc hband hout hq hp
  have huR := hu iv.2 (c.endpoint_roots hiv).2
  have hJ := rawLift_projection d h.η_pos iv.2
  have hj := rawLift_pos d h.η_pos iv.2
  exact wrong_negative_phase_excluded d h hu hΘ hW hexp hder hj.ne'
    (by simpa only [hJ] using huR.1) (by simpa only [hJ] using huR.2.1)
    (by simpa only [hJ] using huR.2.2) hphase
    (realTrace_nonneg_near_right d h.η_pos hj hJ (lt_trans hq.1 hq.2) hband hout)

#print axioms BandCertificate.left_end_excluded
#print axioms BandCertificate.right_end_excluded

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
