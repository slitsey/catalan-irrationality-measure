module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PinnedStrip

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

/-- A literal algebraic boundary expression; it contains no phase integral. -/
noncomputable def bandAlgebraicSine (d : Data) (k : ℤ) (x : ℝ) : ℝ :=
  Real.cos ((k : ℝ)*Real.pi)*(d.phaseExpExtension x (rawLift d x)).im

theorem rawPhase_shifted_sine (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {x : ℝ} (hx : x ∈ baseUncharged d) (hRe : (rawPhase d Θ x).re = 0) (k : ℤ) :
    Real.sin ((rawPhase d Θ x).im-(k : ℝ)*Real.pi) = bandAlgebraicSine d k x := by
  have hjx := rawLift_projection d h.η_pos x
  have he := phaseTrace_exponential d h hΘ hexp (j := rawLift d x)
    ⟨ne_of_gt (rawLift_pos d h.η_pos x),by simpa only [hjx] using hx.1,
      by simpa only [hjx] using hx.2.1,by simpa only [hjx] using hx.2.2⟩
  rw [hjx] at he
  change Complex.exp (rawPhase d Θ x) = d.phaseExpExtension x (rawLift d x) at he
  have hi := congrArg Complex.im he
  rw [Complex.exp_im,hRe,Real.exp_zero,one_mul] at hi
  rw [Real.sin_sub,Real.sin_int_mul_pi,mul_zero,sub_zero,hi]
  exact mul_comm _ _

/-- This pins a whole band from its endpoint multiple and an algebraic sign.
The same statement handles either physical orientation and equal end values. -/
theorem BandCertificate.phase_strip_of_algebraic_sine {d : Data} (c : BandCertificate d)
    (h : d.Admissible) (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) (hlr : iv.1 < iv.2)
    {q : ℝ} (hq : q ∈ Icc iv.1 iv.2) (k : ℤ)
    (hqk : (rawPhase d Θ q).im = (k : ℝ)*Real.pi) (upward : Bool)
    (hs : ∀ x ∈ Ioo iv.1 iv.2, if upward then 0 < bandAlgebraicSine d k x
      else bandAlgebraicSine d k x < 0) :
    ∀ x ∈ Ioo iv.1 iv.2, if upward then
      (k : ℝ)*Real.pi < (rawPhase d Θ x).im ∧
        (rawPhase d Θ x).im < ((k : ℝ)+1)*Real.pi
      else ((k : ℝ)-1)*Real.pi < (rawPhase d Θ x).im ∧
        (rawPhase d Θ x).im < (k : ℝ)*Real.pi := by
  apply phase_strip_of_endpoint_multiple hlr
    (Complex.continuous_im.comp_continuousOn ((rawPhase_continuousOn d h hΘ hexp).mono
      (c.closed_uncharged h hu hiv))) hq k hqk upward
  intro x hx
  dsimp only [Function.comp_def]
  rw [rawPhase_shifted_sine d h hΘ hexp (c.closed_uncharged h hu hiv
    (Ioo_subset_Icc_self hx)) (c.phase_real_closed h hu hΘ hexp hiv hlr x
      (Ioo_subset_Icc_self hx)) k]
  exact hs x hx

#print axioms rawPhase_shifted_sine
#print axioms BandCertificate.phase_strip_of_algebraic_sine

theorem BandCertificate.phase_strip_of_algebraic_sample {d : Data} (c : BandCertificate d)
    (h : d.Admissible) (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) (hlr : iv.1 < iv.2)
    {q : ℝ} (hq : q ∈ Icc iv.1 iv.2) (k : ℤ)
    (hqk : (rawPhase d Θ q).im = (k : ℝ)*Real.pi) (upward : Bool)
    {t : ℝ} (ht : t ∈ Ioo iv.1 iv.2)
    (hs : if upward then 0 < bandAlgebraicSine d k t else bandAlgebraicSine d k t < 0) :
    ∀ x ∈ Ioo iv.1 iv.2, if upward then
      (k : ℝ)*Real.pi < (rawPhase d Θ x).im ∧
        (rawPhase d Θ x).im < ((k : ℝ)+1)*Real.pi
      else ((k : ℝ)-1)*Real.pi < (rawPhase d Θ x).im ∧
        (rawPhase d Θ x).im < (k : ℝ)*Real.pi := by
  have heq : ∀ x ∈ Ioo iv.1 iv.2, bandAlgebraicSine d k x =
      Real.sin ((rawPhase d Θ x).im-(k : ℝ)*Real.pi) := by
    intro x hx
    exact (rawPhase_shifted_sine d h hΘ hexp (c.closed_uncharged h hu hiv
      (Ioo_subset_Icc_self hx)) (c.phase_real_closed h hu hΘ hexp hiv hlr x
        (Ioo_subset_Icc_self hx)) k).symm
  have hc : ContinuousOn (bandAlgebraicSine d k) (Ioo iv.1 iv.2) := by
    have hshift : ContinuousOn (fun x => (rawPhase d Θ x).im-(k : ℝ)*Real.pi)
        (Ioo iv.1 iv.2) :=
      (Complex.continuous_im.comp_continuousOn ((rawPhase_continuousOn d h hΘ hexp).mono
        ((Ioo_subset_Icc_self).trans (c.closed_uncharged h hu hiv)))).sub continuousOn_const
    apply (Real.continuous_sin.comp_continuousOn hshift).congr
    intro x hx
    exact heq x hx
  have hn : ∀ x ∈ Ioo iv.1 iv.2, bandAlgebraicSine d k x ≠ 0 := by
    intro x hx
    rw [heq x hx,Real.sin_sub,Real.sin_int_mul_pi,mul_zero,sub_zero]
    have hΔ := c.negative_inside h hiv hx
    have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
    apply mul_ne_zero (rawPhase_band d h hΘ hexp hE hΔ).2
    rw [Real.cos_int_mul_pi]
    exact zpow_ne_zero k (by norm_num)
  apply c.phase_strip_of_algebraic_sine h hu hΘ hexp hiv hlr hq k hqk upward
  cases upward with
  | true => exact positive_on_preconnected_of_nonzero isPreconnected_Ioo hc hn ht hs
  | false =>
    have hh := positive_on_preconnected_of_nonzero isPreconnected_Ioo hc.neg
      (f := fun x => -bandAlgebraicSine d k x)
      (fun x hx => neg_ne_zero.mpr (hn x hx)) ht (neg_pos.mpr hs)
    intro x hx
    exact neg_pos.mp (hh x hx)

#print axioms BandCertificate.phase_strip_of_algebraic_sample

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
