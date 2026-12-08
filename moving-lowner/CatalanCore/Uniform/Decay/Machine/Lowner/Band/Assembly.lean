module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.SelectEnds

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

variable {d : Data}

/-- The old-band finite end in the literal interface used by Arc. The two
infinity models and the positive-locus regularity are the independent global
inputs used by Arc's three-tip-germ argument. All finite boundary data here
are derived from N1 and the N2 real signs. -/
theorem BandCertificate.band_sphere_ends_of_models (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands)
    (hHL : CoverAux.eval d.H (iv.1 : ℂ) ≠ 0) (hHR : CoverAux.eval d.H (iv.2 : ℂ) ≠ 0)
    (hcL : d.roots.count iv.1 = 1) (hcR : d.roots.count iv.2 = 1)
    (hband : ∀ x ∈ Icc iv.1 iv.2, rawTrace d W x = 0)
    (hleft : ∀ x < iv.1, rawTrace d W x < 0)
    (hright : ∀ x > iv.2, 0 < rawTrace d W x)
    {q J : ℝ} (hq : q ∈ Ioo iv.1 iv.2)
    (hJ : (J-iv.1)*(J-iv.2) = 0)
    (hmark : (rawPhase d Θ q).im*(2*J-iv.1-iv.2) > 0)
    (hInf : InfinityEndModels W)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0)
    (horder : analyticOrderAt W I = 3) :
    ∃ j : ℝ, ∃ E : Arc.Ends W (OnePoint ℂ),
      d.realProjection j = J ∧ E.embed = sphereEmbed ∧ E.point = spherePoints j ∧
      E.height 0 = ((|(rawPhase d W J).im| : ℝ) : WithTop ℝ) ∧ E.height 1 = ⊤ ∧ E.height 2 = ⊤ := by
  have hproj : ∀ j : ℝ, j ≠ 0 → MapClusterPt ((j : ℂ) : OnePoint ℂ)
      (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed → d.realProjection j = J :=
    fun j hj hc => c.finite_cluster_projection h hu hΘ hW hexp hder hodd hiv hHL hHR hcL hcR
      hband hleft hright hq hJ hmark hj hc
  have hJends : J = iv.1 ∨ J = iv.2 :=
    (mul_eq_zero.mp hJ).imp sub_eq_zero.mp sub_eq_zero.mp
  have hJroot : J ∈ d.roots := by
    rcases hJends with hh | hh
    · rw [hh]; exact (c.endpoint_roots hiv).1
    · rw [hh]; exact (c.endpoint_roots hiv).2
  have hHJ : CoverAux.eval d.H (J : ℂ) ≠ 0 := by
    rcases hJends with hh | hh
    · simpa only [hh] using hHL
    · simpa only [hh] using hHR
  have hcJ : d.roots.count J = 1 := by
    rcases hJends with hh | hh
    · simpa only [hh] using hcL
    · simpa only [hh] using hcR
  obtain ⟨F,hFp,hFh⟩ := four_ends_of_simple_endpoint d h hu hΘ hW hexp hder hodd hJroot hHJ hcJ hproj hInf
  have hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z :=
    fun z hz => hW.analyticAt (upper_open.mem_nhds hz)
  obtain ⟨j,E,hj,hEe,hEp,hEh⟩ := three_ends_of_four (rawLift_pos d h.η_pos J) F hFp hFh hhol hreg horder
  refine ⟨j,E,?_,hEe,hEp,hEh⟩
  rcases hj with hj | hj
  · rw [hj]
    exact rawLift_projection d h.η_pos J
  · rw [hj,realProjection_deck]
    exact rawLift_projection d h.η_pos J

theorem positive_locus_regular_of_H_one (d : Data) (h : d.Admissible) (hH : d.H = 1)
    {Θ W : ℂ → ℂ} (hW0 : W I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) :
    ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0 := by
  intro z hz hc
  have hi : z ≠ I := by
    intro hh
    have hp := hz.2.2
    rw [hh,hW0,Complex.zero_im] at hp
    exact lt_irrefl _ hp
  have hh := d.critical_over_H h hexp hder hz.1 hi hc
  simpa [hH,CoverAux.eval] using hh

#print axioms BandCertificate.band_sphere_ends_of_models

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
