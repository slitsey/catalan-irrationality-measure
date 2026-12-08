module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ProspectiveDensity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

variable {d : Data}

theorem BandCertificate.density_le (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) {a b M : ℝ} (hb : b ≠ 0)
    (hl : rawDensity d Θ a b iv.1 ≤ M) (hr : rawDensity d Θ a b iv.2 ≤ M)
    (hp : ∀ x ∈ (criticalPolynomial d).roots, x ∈ Ioo iv.1 iv.2 → rawDensity d Θ a b x ≤ M) :
    ∀ x ∈ Icc iv.1 iv.2, rawDensity d Θ a b x ≤ M := by
  have heq : ∀ x, rawDensity d Θ (M-a) (-b) x = M-rawDensity d Θ a b x := by
    intro x
    unfold rawDensity
    ring
  have hh := c.density_nonnegative h hu hΘ hexp hiv (neg_ne_zero.mpr hb)
    (by rw [heq]; linarith) (by rw [heq]; linarith)
    (by intro x hx hxi; rw [heq]; linarith [hp x hx hxi])
  intro x hx
  have hxx := hh x hx
  rw [heq] at hxx
  linarith

theorem prospectiveDensity_le_from_finite (d : Data) (c : BandCertificate d)
    (h : d.Admissible) (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (J M : ℝ) (hM : 0 ≤ M) (hJ : ∀ iv ∈ c.bands, J ≤ iv.1 ∨ iv.2 ≤ J)
    (hend : ∀ iv ∈ c.bands, prospectiveDensity d Θ J iv.1 ≤ M ∧ prospectiveDensity d Θ J iv.2 ≤ M)
    (hband : ∀ iv ∈ c.bands,
      rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) iv.1 ≤ M ∧
      rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) iv.2 ≤ M)
    (hcrit : ∀ iv ∈ c.bands, ∀ x ∈ (criticalPolynomial d).roots, x ∈ Ioo iv.1 iv.2 →
      rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) x ≤ M)
    (hgap : ∀ p ∈ gapPatterns d c J, prospectiveDensity d Θ J (gapRepresentative d c J p) ≤ M) :
    ∀ x : ℝ, prospectiveDensity d Θ J x ≤ M := by
  classical
  intro x
  by_cases hx : x ∈ baseUncharged d
  · by_cases hclosed : ∃ iv ∈ c.bands, x ∈ Icc iv.1 iv.2
    · obtain ⟨iv,hiv,hxi⟩ := hclosed
      by_cases hl : x = iv.1
      · simpa only [hl] using (hend iv hiv).1
      by_cases hr : x = iv.2
      · simpa only [hr] using (hend iv hiv).2
      have hxo : x ∈ Ioo iv.1 iv.2 :=
        ⟨lt_of_le_of_ne hxi.1 (Ne.symm hl),lt_of_le_of_ne hxi.2 hr⟩
      have hb := c.density_le h hu hΘ hexp hiv (bandFactor_ne_zero J iv)
        (hband iv hiv).1 (hband iv hiv).2 (hcrit iv hiv) x hxi
      rw [prospectiveDensity_eq d Θ J hx]
      change 1+nodeDensity d.e x+sideFactor J x*(rawPhase d Θ x).im ≤ M
      rw [c.nodeDensity_constant h hu hiv hxi,sideFactor_on_band (hJ iv hiv) hxo]
      exact hb
    · have hout : ∀ iv ∈ c.bands, x ∉ Icc iv.1 iv.2 := by
        intro iv hiv hxi
        exact hclosed ⟨iv,hiv,hxi⟩
      obtain ⟨p,hp,hxp⟩ := exists_gapPattern d c J hx hout
      let q := gapRepresentative d c J p
      have hqp : q ∈ gapCell d c J p := gapRepresentative_mem d c J hp
      have hphase := rawPhase_constant_on_gap d c h hΘ.continuousOn hexp
        (gapCell_convex d c h J p).isPreconnected (fun _ hz => hz.2.1)
        (fun _ hz iv hiv hzo => hz.2.2 iv hiv ⟨hzo.1.le,hzo.2.le⟩) hqp x hxp
      obtain ⟨hm,hs⟩ := gapCell_coefficients d c J hxp hqp
      rw [prospectiveDensity_eq d Θ J hx]
      change 1+nodeDensity d.e x+sideFactor J x*(rawPhase d Θ x).im ≤ M
      rw [hm,hs,hphase]
      have hqv := hgap p hp
      rw [prospectiveDensity_eq d Θ J hqp.2.1] at hqv
      exact hqv
  · simpa only [prospectiveDensity,if_neg hx] using hM

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
