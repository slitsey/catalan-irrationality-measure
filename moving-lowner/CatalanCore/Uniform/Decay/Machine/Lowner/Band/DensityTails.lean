module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityPhaseRaw
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ProspectiveDensity
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem gap_phase_eq_limit (d : Data) (c : BandCertificate d) (h : d.Admissible)
    {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {G : Set ℝ} (hG : IsPreconnected G) (hu : G ⊆ baseUncharged d)
    (hout : ∀ x ∈ G, ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2)
    {F : Filter ℝ} [NeBot F] (hFG : G ∈ F) {v : ℝ}
    (hv : Tendsto (fun x => (rawPhase d Θ x).im) F (𝓝 v)) {q : ℝ} (hq : q ∈ G) :
    ∀ x ∈ G, (rawPhase d Θ x).im = v := by
  have hc := rawPhase_constant_on_gap d c h hΘ hexp hG hu hout hq
  have ht : Tendsto (fun x => (rawPhase d Θ x).im) F (𝓝 (rawPhase d Θ q).im) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hFG] with x hx
    exact (hc x hx).symm
  have he := tendsto_nhds_unique ht hv
  intro x hx
  exact (hc x hx).trans he

theorem prospectiveDensity_zero_outside_cuts (d : Data) (c : BandCertificate d)
    (h : d.Admissible) {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) (J : ℝ)
    (hl : Tendsto (rawPhase d Θ) atBot (𝓝 (-(Real.pi : ℂ)*I)))
    (hr : Tendsto (rawPhase d Θ) atTop (𝓝 ((Real.pi : ℂ)*I))) :
    ∀ x : ℝ, x ∉ Icc (densityCutMin d J) (densityCutMax d J) → prospectiveDensity d Θ J x = 0 := by
  classical
  have hleft (x : ℝ) (hx : x < densityCutMin d J) :
      x ∈ baseUncharged d ∧ ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2 := by
    refine ⟨baseUncharged_of_not_mem_densityCuts d h J x (fun hq =>
      (not_lt_of_ge (densityCut_min_le d J hq)) hx),?_⟩
    intro iv hiv hxi
    have hcut : iv.1 ∈ densityCuts d J := by simp [densityCuts,(c.endpoint_roots hiv).1]
    exact not_lt_of_ge ((densityCut_min_le d J hcut).trans hxi.1.le) hx
  have hright (x : ℝ) (hx : densityCutMax d J < x) :
      x ∈ baseUncharged d ∧ ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2 := by
    refine ⟨baseUncharged_of_not_mem_densityCuts d h J x (fun hq =>
      (not_lt_of_ge (densityCut_le_max d J hq)) hx),?_⟩
    intro iv hiv hxi
    have hcut : iv.2 ∈ densityCuts d J := by simp [densityCuts,(c.endpoint_roots hiv).2]
    exact not_lt_of_ge (hxi.2.le.trans (densityCut_le_max d J hcut)) hx
  have hliml : Tendsto (fun x => (rawPhase d Θ x).im) atBot (𝓝 (-Real.pi)) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hl
  have hlimr : Tendsto (fun x => (rawPhase d Θ x).im) atTop (𝓝 Real.pi) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hr
  have hpl := gap_phase_eq_limit d c h hΘ hexp isPreconnected_Iio
    (fun x hx => (hleft x hx).1) (fun x hx => (hleft x hx).2)
    (eventually_lt_atBot (densityCutMin d J)) hliml
    (show densityCutMin d J-1 ∈ Iio (densityCutMin d J) by simp)
  have hpr := gap_phase_eq_limit d c h hΘ hexp isPreconnected_Ioi
    (fun x hx => (hright x hx).1) (fun x hx => (hright x hx).2)
    (eventually_gt_atTop (densityCutMax d J)) hlimr
    (show densityCutMax d J+1 ∈ Ioi (densityCutMax d J) by simp)
  intro x hx
  have hout : x < densityCutMin d J ∨ densityCutMax d J < x := by
    rcases not_and_or.mp hx with hh | hh
    · exact Or.inl (lt_of_not_ge hh)
    · exact Or.inr (lt_of_not_ge hh)
  rcases hout with hx | hx
  · have h0 : x < 0 := hx.trans_le (densityCut_min_le d J (by simp [densityCuts]))
    have h1 : x < 1 := by linarith
    have hJ : x < J := hx.trans_le (densityCut_min_le d J (by simp [densityCuts]))
    rw [prospectiveDensity_eq d Θ J (hleft x hx).1]
    change 1+nodeDensity d.e x+sideFactor J x*(rawPhase d Θ x).im = 0
    rw [hpl x hx]
    simp [nodeDensity,sideFactor,hJ,not_lt.mpr h0.le,not_lt.mpr h1.le,Real.pi_ne_zero]
  · have h1 : 1 < x := (densityCut_le_max d J (by simp [densityCuts])).trans_lt hx
    have he : d.e < x := (densityCut_le_max d J (by simp [densityCuts])).trans_lt hx
    have hJ : J < x := (densityCut_le_max d J (by simp [densityCuts])).trans_lt hx
    rw [prospectiveDensity_eq d Θ J (hright x hx).1]
    change 1+nodeDensity d.e x+sideFactor J x*(rawPhase d Θ x).im = 0
    rw [hpr x hx]
    simp [nodeDensity,sideFactor,not_lt.mpr hJ.le,not_lt.mpr h1.le,not_lt.mpr he.le,Real.pi_ne_zero]

theorem prospectiveDensity_compactSupport_of_N1 (d : Data) (c : BandCertificate d)
    (h : d.Admissible)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hW : DifferentiableOn ℂ W upper) (hW0 : W I = 0)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hmark : phaseInfinityValue d = (Real.pi : ℂ)*I) (J : ℝ) :
    HasCompactSupport (prospectiveDensity d Θ J) := by
  obtain ⟨f,B,hf,hf0,hfd,hB,hB0,hfe,hBe⟩ := infinity_closed_germs d h hN hD hr hΘ hΘ0 hexp hW hW0 hder hmark
  obtain ⟨hl,hr⟩ := rawPhase_limits_of_closed_germ d h hΘ hΘ0 hexp hf hf0 hfe
  exact HasCompactSupport.intro isCompact_Icc
    (prospectiveDensity_zero_outside_cuts d c h hΘ.continuousOn hexp J hl hr)

#print axioms prospectiveDensity_compactSupport_of_N1

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
