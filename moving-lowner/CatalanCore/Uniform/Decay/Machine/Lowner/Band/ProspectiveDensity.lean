module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.DensityCoefficients

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

/-- The prospective physical jump, with its density representative normalized
to zero at the finite charged denominator set. -/
noncomputable def prospectiveDensity (d : Data) (Θ : ℂ → ℂ) (J x : ℝ) : ℝ := by
  classical
  exact if x ∈ baseUncharged d then rawDensity d Θ (1+nodeDensity d.e x) (sideFactor J x) x else 0

theorem prospectiveDensity_eq (d : Data) (Θ : ℂ → ℂ) (J : ℝ) {x : ℝ}
    (hx : x ∈ baseUncharged d) :
    prospectiveDensity d Θ J x = rawDensity d Θ (1+nodeDensity d.e x) (sideFactor J x) x := by
  simp only [prospectiveDensity,if_pos hx]

/-- N3 is a finite test: endpoint and algebraic stationary values on each band,
and one representative of each of the finitely many complementary cut cells.
No whole-interval density or phase inequality is an input. -/
theorem prospectiveDensity_nonnegative_from_finite (d : Data) (c : BandCertificate d)
    (h : d.Admissible) (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (J : ℝ) (hJ : ∀ iv ∈ c.bands, J ≤ iv.1 ∨ iv.2 ≤ J)
    (hend : ∀ iv ∈ c.bands, 0 ≤ prospectiveDensity d Θ J iv.1 ∧ 0 ≤ prospectiveDensity d Θ J iv.2)
    (hband : ∀ iv ∈ c.bands,
      0 ≤ rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) iv.1 ∧
      0 ≤ rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) iv.2)
    (hcrit : ∀ iv ∈ c.bands, ∀ x ∈ (criticalPolynomial d).roots, x ∈ Ioo iv.1 iv.2 →
      0 ≤ rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) x)
    (hgap : ∀ p ∈ gapPatterns d c J,
      0 ≤ prospectiveDensity d Θ J (gapRepresentative d c J p)) :
    ∀ x : ℝ, 0 ≤ prospectiveDensity d Θ J x := by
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
      have hb := c.density_nonnegative h hu hΘ hexp hiv (bandFactor_ne_zero J iv)
        (hband iv hiv).1 (hband iv hiv).2 (hcrit iv hiv) x hxi
      rw [prospectiveDensity_eq d Θ J hx]
      change 0 ≤ 1+nodeDensity d.e x+sideFactor J x*(rawPhase d Θ x).im
      rw [c.nodeDensity_constant h hu hiv hxi,sideFactor_on_band (hJ iv hiv) hxo]
      exact hb
    · have hout : ∀ iv ∈ c.bands, x ∉ Icc iv.1 iv.2 := by
        intro iv hiv hxi
        exact hclosed ⟨iv,hiv,hxi⟩
      obtain ⟨p,hp,hxp⟩ := exists_gapPattern d c J hx hout
      let q := gapRepresentative d c J p
      have hqp : q ∈ gapCell d c J p := gapRepresentative_mem d c J hp
      have hqv := hgap p hp
      rw [prospectiveDensity_eq d Θ J hqp.2.1] at hqv
      have hb := rawDensity_nonnegative_on_gap d c h hΘ.continuousOn hexp
        (gapCell_convex d c h J p).isPreconnected (fun _ hz => hz.2.1)
        (fun _ hz iv hiv hzo => hz.2.2 iv hiv ⟨hzo.1.le,hzo.2.le⟩) hqp hqv x hxp
      obtain ⟨hm,hs⟩ := gapCell_coefficients d c J hxp hqp
      rw [prospectiveDensity_eq d Θ J hx]
      change 0 ≤ 1+nodeDensity d.e x+sideFactor J x*(rawPhase d Θ x).im
      rw [hm,hs]
      exact hb
  · simp only [prospectiveDensity,if_neg hx,le_refl]

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
