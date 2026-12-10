module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.RightEndpoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Exclusion

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

variable {d : Data}

theorem BandCertificate.left_phase_positive (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands)
    (hH : CoverAux.eval d.H (iv.1 : ℂ) ≠ 0) (hc : d.roots.count iv.1 = 1)
    (hband : ∀ x ∈ Icc iv.1 iv.2, rawTrace d W x = 0)
    (hout : ∀ x < iv.1, rawTrace d W x ≤ 0)
    {q : ℝ} (hq : q ∈ Ioo iv.1 iv.2) (hp : 0 < (rawPhase d Θ q).im) :
    0 < (rawPhase d Θ iv.1).im := by
  have hlr : iv.1 < iv.2 := lt_trans hq.1 hq.2
  have hpos := c.phase_positive h hu hΘ.continuousOn hexp hiv hq hp
  have huL := hu iv.1 (c.endpoint_roots hiv).1
  have hn : rawPhase d Θ iv.1 ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hneg⟩ := zero_phase_left_has_negative_band_point d h hu hΘ hW hexp hder
      hlr huL.1 huL.2.1 huL.2.2 hH hc hz hband hout
    linarith [hpos x hx]
  have hcont := Complex.continuous_im.comp_continuousOn
    ((rawPhase_continuousOn d h hΘ.continuousOn hexp).mono (c.closed_uncharged h hu hiv))
  have hnonneg := nonnegative_closed_of_positive hlr hcont hpos iv.1 (left_mem_Icc.mpr hlr.le)
  have hre := c.phase_real_closed h hu hΘ.continuousOn hexp hiv hlr iv.1 (left_mem_Icc.mpr hlr.le)
  have hne : (rawPhase d Θ iv.1).im ≠ 0 := by
    intro hh
    apply hn
    apply Complex.ext
    · simpa using hre
    · simpa using hh
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

theorem BandCertificate.right_phase_negative (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands)
    (hH : CoverAux.eval d.H (iv.2 : ℂ) ≠ 0) (hc : d.roots.count iv.2 = 1)
    (hband : ∀ x ∈ Icc iv.1 iv.2, rawTrace d W x = 0)
    (hout : ∀ x > iv.2, 0 ≤ rawTrace d W x)
    {q : ℝ} (hq : q ∈ Ioo iv.1 iv.2) (hp : (rawPhase d Θ q).im < 0) :
    (rawPhase d Θ iv.2).im < 0 := by
  have hlr : iv.1 < iv.2 := lt_trans hq.1 hq.2
  have hneg := c.phase_negative h hu hΘ.continuousOn hexp hiv hq hp
  have huR := hu iv.2 (c.endpoint_roots hiv).2
  have hn : rawPhase d Θ iv.2 ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hpos⟩ := zero_phase_right_has_positive_band_point d h hu hΘ hW hexp hder
      hlr huR.1 huR.2.1 huR.2.2 hH hc hz hband hout
    linarith [hneg x hx]
  have hcont : ContinuousOn (fun x => -(rawPhase d Θ x).im) (Icc iv.1 iv.2) :=
    (Complex.continuous_im.comp_continuousOn
      ((rawPhase_continuousOn d h hΘ.continuousOn hexp).mono (c.closed_uncharged h hu hiv))).neg
  have hnonneg := nonnegative_closed_of_positive hlr hcont
    (fun x hx => neg_pos.mpr (hneg x hx)) iv.2 (right_mem_Icc.mpr hlr.le)
  have hre := c.phase_real_closed h hu hΘ.continuousOn hexp hiv hlr iv.2 (right_mem_Icc.mpr hlr.le)
  have hne : (rawPhase d Θ iv.2).im ≠ 0 := by
    intro hh
    apply hn
    apply Complex.ext
    · simpa using hre
    · simpa using hh
  exact lt_of_le_of_ne (neg_nonneg.mp hnonneg) hne

theorem rawLift_realProjection (d : Data) (hη : 0 < d.η) {x : ℝ} (hx : 0 < x) :
    rawLift d (d.realProjection x) = x :=
  realProjection_injective_pos d hη (rawLift_pos d hη _) hx (rawLift_projection d hη _)

theorem realTrace_eq_rawTrace_pos (d : Data) (hη : 0 < d.η) (W : ℂ → ℂ) {x : ℝ} (hx : 0 < x) :
    realTrace W x = rawTrace d W (d.realProjection x) := by
  change realTrace W x = realTrace W (rawLift d (d.realProjection x))
  rw [rawLift_realProjection d hη hx]

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
