module
public import CatalanCore.Uniform.Decay.Machine.Lowner.MomentDomain
public import CatalanCore.Uniform.Decay.Machine.Lowner.SegmentTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.TailGlue
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Polygon
open Set MeasureTheory

theorem moment_ray_integrable (D : ClassDRationalDesign) (a b : ℕ) {σ : ℝ} {p d : ℂ}
    (hσ : |σ| = 1) (hp : 0 < σ * p.im) (hd : 0 < σ * d.im) :
    IntegrableOn (fun t : ℝ => D.periodicMoment a b (p + (t : ℂ) * d) * d) (Ioi 0) := by
  apply integrableOn_ray hp.le hd (D.sourceBound_nonneg (by norm_num : (0 : ℝ) < 1 / 4))
    (D.norm_periodicMoment_high a b hσ)
  intro t ht
  apply (moment_differentiable_off_axis D a b ?_).continuousAt
  intro he
  have hh : 0 < σ * (p + (t : ℂ) * d).im := by
    rw [im_ray]
    nlinarith [mul_nonneg ht hd.le]
  rw [he, mul_zero] at hh
  exact lt_irrefl _ hh
theorem moment_path_polyI (D : ClassDRationalDesign) (a b : ℕ) {x σ B T : ℝ} {p d : ℂ}
    {γ : ℝ → ℂ} (hx : x < 0) (hσ : |σ| = 1) (hT : 0 < T)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x)
    (hγ : LocallyLipschitzOn (Ici 0) γ) (hzero : γ 0 = (x : ℂ))
    (hcone : ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * (σ * (γ t).im))
    (hp : 0 < σ * p.im) (hd : 0 < σ * d.im)
    (htail : ∀ t ≥ T, γ t = p + ((t - T : ℝ) : ℂ) * d) :
    IntegrableOn (fun t => D.periodicMoment a b (γ t) * deriv γ t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), D.periodicMoment a b (γ t) * deriv γ t) =
      polyI (D.periodicMoment a b) (x : ℂ) [p] d := by
  obtain ⟨δ, hδ, hdiff⟩ := moment_coneDomain D a b hx hclear
  have hγ' : LocallyLipschitzOn (uIcc (0 : ℝ) T) γ := hγ.mono (by
    rw [uIcc_of_le hT.le]
    exact Icc_subset_Ici_self)
  have hmap : MapsTo γ (uIcc (0 : ℝ) T) (coneTube x B δ σ) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) T := by simpa [uIcc_of_le hT.le] using ht
    exact mem_coneTube x B δ σ hδ (hcone t ht'.1)
  have hcont := ((hdiff B σ).continuousOn).mono (image_subset_iff.mpr hmap)
  have hi := locallyLipschitz_intervalIntegrable hγ' hcont
  have hray := moment_ray_integrable D a b hσ hp hd
  obtain ⟨hInt, heq⟩ := integral_path_tail hT.le htail hi hray
  refine ⟨hInt, heq.trans ?_⟩
  rw [convex_path_eq_segI (coneTube_open x B δ σ) (coneTube_convex x B δ σ)
    (hdiff B σ) hγ' hmap, hzero]
  have hend : γ T = p := by simpa using htail T le_rfl
  rw [hend]
  simp [polyI, chainI, segI_self]

theorem moment_singleton_polyI (D : ClassDRationalDesign) (a b : ℕ) {x σ B : ℝ} {p d : ℂ}
    (hx : x < 0) (hσ : |σ| = 1)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x)
    (hcone : |p.re - x| ≤ B * (σ * p.im)) (hp : 0 < σ * p.im) (hd : 0 < σ * d.im) :
    (∫ t in Ioi (0 : ℝ), D.periodicMoment a b (pathPt d (x : ℂ) [p] t) *
      pathDer d (x : ℂ) [p] t) = polyI (D.periodicMoment a b) (x : ℂ) [p] d := by
  obtain ⟨δ, hδ, hdiff⟩ := moment_coneDomain D a b hx hclear
  have hxmem : (x : ℂ) ∈ coneTube x B δ σ := by simpa [coneTube] using hδ
  have hpmem := mem_coneTube x B δ σ hδ hcone
  apply (pathInt_eq (D.periodicMoment a b) d [p] (x : ℂ) ?_ (by
    simpa using moment_ray_integrable D a b hσ hp hd)).2
  intro z hz
  have hz' : z ∈ segment ℝ (x : ℂ) p := by simpa [chainSet] using hz
  have hmem := (coneTube_convex x B δ σ).segment_subset hxmem hpmem hz'
  exact ((hdiff B σ).differentiableAt ((coneTube_open x B δ σ).mem_nhds hmem)).continuousAt
end CatalanCore.Uniform.Decay.Machine.Lowner


