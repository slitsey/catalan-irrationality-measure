module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Density

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem positive_on_preconnected_of_nonzero {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0)
    {q : ℝ} (hq : q ∈ s) (hp : 0 < f q) : ∀ x ∈ s, 0 < f x := by
  intro x hx
  by_contra hh
  obtain ⟨y,hy,hey⟩ := hs.intermediate_value hx hq hf ⟨le_of_not_gt hh,hp.le⟩
  exact hn y hy hey

variable {d : Data}

theorem nonnegative_closed_of_positive {f : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hf : ContinuousOn f (Icc l r)) (hp : ∀ x ∈ Ioo l r, 0 < f x) :
    ∀ x ∈ Icc l r, 0 ≤ f x := by
  intro x hx
  haveI : NeBot (𝓝[Ioo l r] x) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hlr.ne]
    exact hx)
  apply ge_of_tendsto ((hf x hx).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hp y hy).le

theorem BandCertificate.phase_real_closed (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) (hlr : iv.1 < iv.2) :
    ∀ x ∈ Icc iv.1 iv.2, (rawPhase d Θ x).re = 0 := by
  have hc := (rawPhase_continuousOn d h hΘ hexp).mono (c.closed_uncharged h hu hiv)
  have heq : EqOn (fun x => (rawPhase d Θ x).re) (fun _ => 0) (Ioo iv.1 iv.2) := by
    intro x hx
    have hΔ := c.negative_inside h hiv hx
    have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
    exact (rawPhase_band d h hΘ hexp hE hΔ).1
  apply heq.of_subset_closure (Complex.continuous_re.comp_continuousOn hc) continuousOn_const Ioo_subset_Icc_self
  rw [closure_Ioo hlr.ne]


theorem BandCertificate.phase_positive (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) {q : ℝ} (hq : q ∈ Ioo iv.1 iv.2)
    (hp : 0 < (rawPhase d Θ q).im) : ∀ x ∈ Ioo iv.1 iv.2, 0 < (rawPhase d Θ x).im := by
  have hc := (rawPhase_continuousOn d h hΘ hexp).mono
    ((Ioo_subset_Icc_self).trans (c.closed_uncharged h hu hiv))
  apply positive_on_preconnected_of_nonzero isPreconnected_Ioo
    (Complex.continuous_im.comp_continuousOn hc) ?_ hq hp
  intro x hx hh
  change (rawPhase d Θ x).im = 0 at hh
  have hΔ := c.negative_inside h hiv hx
  have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
  have hs := (rawPhase_band d h hΘ hexp hE hΔ).2
  rw [hh,Real.sin_zero] at hs
  exact hs rfl

theorem BandCertificate.phase_negative (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) {q : ℝ} (hq : q ∈ Ioo iv.1 iv.2)
    (hp : (rawPhase d Θ q).im < 0) : ∀ x ∈ Ioo iv.1 iv.2, (rawPhase d Θ x).im < 0 := by
  have hc := (rawPhase_continuousOn d h hΘ hexp).mono
    ((Ioo_subset_Icc_self).trans (c.closed_uncharged h hu hiv))
  have hh := positive_on_preconnected_of_nonzero isPreconnected_Ioo
    (Complex.continuous_im.comp_continuousOn hc).neg (f := fun x => -(rawPhase d Θ x).im) (by
      intro x hx hxx
      have hΔ := c.negative_inside h hiv hx
      have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
      have hs := (rawPhase_band d h hΘ hexp hE hΔ).2
      have heq : (rawPhase d Θ x).im = 0 := neg_eq_zero.mp hxx
      rw [heq,Real.sin_zero] at hs
      exact hs rfl) hq (neg_pos.mpr hp)
  intro x hx
  exact neg_pos.mp (hh x hx)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
