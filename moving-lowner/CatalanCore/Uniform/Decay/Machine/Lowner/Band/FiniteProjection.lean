module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InteriorExclusion

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

variable {d : Data}

/-- Every finite nonzero escaping positive level lies over the endpoint selected
by the N1 midpoint phase formula. The N2 real signs exclude the complement. -/
theorem BandCertificate.finite_cluster_projection (c : BandCertificate d) (h : d.Admissible)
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
    {j : ℝ} (hj : j ≠ 0)
    (hcl : MapClusterPt ((j : ℂ) : OnePoint ℂ)
      (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed) :
    d.realProjection j = J := by
  have ht : ∀ t : ℝ, t ≠ 0 → Tendsto W (𝓝[upper] (t : ℂ)) (𝓝 (boundaryTrace W t)) := by
    intro t ht
    exact tendsto_extendFrom (all_finite_boundary_limits d h hu hΘ hW hexp hder t ht)
  have hb := (sphere_cluster_trace hcl (ht j hj)).1
  have hsigned := boundaryTrace_signed d h.η_pos hodd ht hj
  have hUzero : rawTrace d W (d.realProjection j) = 0 := by
    by_cases hpj : 0 < j
    · rw [if_pos hpj] at hsigned
      have hh : realTrace W j = rawTrace d W (d.realProjection j) := congrArg Complex.re hsigned
      exact hh.symm.trans hb
    · rw [if_neg hpj] at hsigned
      have hh : realTrace W j = -rawTrace d W (d.realProjection j) := by
        change (boundaryTrace W j).re = -(rawPhase d W (d.realProjection j)).re
        simpa only [Complex.neg_re] using congrArg Complex.re hsigned
      exact neg_eq_zero.mp (hh.symm.trans hb)
  have hx : d.realProjection j ∈ Icc iv.1 iv.2 := by
    constructor
    · by_contra hn
      have hh := hleft _ (lt_of_not_ge hn)
      rw [hUzero] at hh
      exact lt_irrefl _ hh
    · by_contra hn
      have hh := hright _ (lt_of_not_ge hn)
      rw [hUzero] at hh
      exact lt_irrefl _ hh
  have hxends : d.realProjection j = iv.1 ∨ d.realProjection j = iv.2 := by
    by_cases hl : d.realProjection j = iv.1
    · exact Or.inl hl
    by_cases hr : d.realProjection j = iv.2
    · exact Or.inr hr
    have hxi : d.realProjection j ∈ Ioo iv.1 iv.2 :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm hl),lt_of_le_of_ne hx.2 hr⟩
    exact False.elim (not_cluster_of_raw_zero_exclusion d h.η_pos hodd hj
      (c.interior_zero_exclusion h hu hΘ hW hexp hder hiv hband hxi) hcl)
  have hJends : J = iv.1 ∨ J = iv.2 :=
    (mul_eq_zero.mp hJ).imp sub_eq_zero.mp sub_eq_zero.mp
  have hlr : iv.1 < iv.2 := lt_trans hq.1 hq.2
  rcases hJends with hJl | hJr
  · rw [hJl] at hmark ⊢
    have hk : (rawPhase d Θ q).im < 0 := by nlinarith
    rcases hxends with hxl | hxr
    · exact hxl
    have hphase := c.right_phase_negative h hu hΘ hW hexp hder hiv hHR hcR hband
      (fun x hx => (hright x hx).le) hq hk
    have huR := hu iv.2 (c.endpoint_roots hiv).2
    have hjR := rawLift_pos d h.η_pos iv.2
    have hJR := rawLift_projection d h.η_pos iv.2
    have he := wrong_negative_phase_zero_exclusion d h hu hΘ hW hexp hder hjR.ne'
      (by simpa only [hJR] using huR.1) (by simpa only [hJR] using huR.2.1)
      (by simpa only [hJR] using huR.2.2) hphase
      (realTrace_nonneg_near_right d h.η_pos hjR hJR hlr hband (fun x hx => (hright x hx).le))
    apply False.elim
    apply not_cluster_of_raw_zero_exclusion d h.η_pos hodd hj _ hcl
    simpa only [hxr] using he
  · rw [hJr] at hmark ⊢
    have hk : 0 < (rawPhase d Θ q).im := by nlinarith
    rcases hxends with hxl | hxr
    · have hphase := c.left_phase_positive h hu hΘ hW hexp hder hiv hHL hcL hband
        (fun x hx => (hleft x hx).le) hq hk
      have huL := hu iv.1 (c.endpoint_roots hiv).1
      have hjL := rawLift_pos d h.η_pos iv.1
      have hJL := rawLift_projection d h.η_pos iv.1
      have he := wrong_positive_phase_zero_exclusion d h hu hΘ hW hexp hder hjL.ne'
        (by simpa only [hJL] using huL.1) (by simpa only [hJL] using huL.2.1)
        (by simpa only [hJL] using huL.2.2) hphase
        (realTrace_nonpos_near_left d h.η_pos hjL hJL hlr hband (fun x hx => (hleft x hx).le))
      apply False.elim
      apply not_cluster_of_raw_zero_exclusion d h.η_pos hodd hj _ hcl
      simpa only [hxl] using he
    · exact hxr

#print axioms BandCertificate.finite_cluster_projection

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
