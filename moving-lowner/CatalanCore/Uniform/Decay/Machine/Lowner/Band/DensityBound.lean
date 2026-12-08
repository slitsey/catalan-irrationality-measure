module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.DensityUpper
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def densityTestValues (d : Data) (c : BandCertificate d) (Θ : ℂ → ℂ) (J : ℝ) : Finset ℝ := by
  classical
  exact {0} ∪ ((c.bands.toFinset.biUnion fun iv =>
    {prospectiveDensity d Θ J iv.1,prospectiveDensity d Θ J iv.2,
      rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) iv.1,
      rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) iv.2} ∪
    (criticalPolynomial d).roots.toFinset.image (fun x => rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) x)) ∪
    (gapPatterns d c J).image (fun p => prospectiveDensity d Θ J (gapRepresentative d c J p)))

/-- A global upper bound is the maximum of finitely many endpoint, stationary,
and gap values. No interval bound is supplied. -/
theorem prospectiveDensity_bounded (d : Data) (c : BandCertificate d)
    (h : d.Admissible) (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (J : ℝ) (hJ : ∀ iv ∈ c.bands, J ≤ iv.1 ∨ iv.2 ≤ J) :
    ∃ M ≥ 0, ∀ x : ℝ, prospectiveDensity d Θ J x ≤ M := by
  classical
  let s := densityTestValues d c Θ J
  have h0 : 0 ∈ s := by simp [s,densityTestValues]
  let M := s.sup' ⟨0,h0⟩ id
  have hM : ∀ y ∈ s, y ≤ M := fun y hy => Finset.le_sup' id hy
  have hB : ∀ iv ∈ c.bands, ∀ y ∈
      ({prospectiveDensity d Θ J iv.1,prospectiveDensity d Θ J iv.2,
        rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) iv.1,
        rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) iv.2} ∪
      (criticalPolynomial d).roots.toFinset.image
        (fun x => rawDensity d Θ (1+nodeDensity d.e iv.1) (bandFactor J iv) x)), y ∈ s := by
    intro iv hiv y hy
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨iv,List.mem_toFinset.mpr hiv,hy⟩
  refine ⟨M,hM 0 h0,prospectiveDensity_le_from_finite d c h hu hΘ hexp J M (hM 0 h0) hJ ?_ ?_ ?_ ?_⟩
  · intro iv hiv
    constructor
    · apply hM
      apply hB iv hiv
      exact Finset.mem_union_left _ (by simp)
    · apply hM
      apply hB iv hiv
      exact Finset.mem_union_left _ (by simp)
  · intro iv hiv
    constructor
    · apply hM
      apply hB iv hiv
      exact Finset.mem_union_left _ (by simp)
    · apply hM
      apply hB iv hiv
      exact Finset.mem_union_left _ (by simp)
  · intro iv hiv x hx hxi
    apply hM
    apply hB iv hiv
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Multiset.mem_toFinset.mpr hx,rfl⟩)
  · intro p hp
    apply hM
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨p,hp,rfl⟩

#print axioms prospectiveDensity_bounded

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
