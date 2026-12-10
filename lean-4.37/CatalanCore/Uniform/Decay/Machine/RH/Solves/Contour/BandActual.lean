module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandGeometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermLensActual
@[expose] public section
set_option autoImplicit false
open Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem star_mem_ball_real {x r : ℝ} {z : ℂ} (hz : z ∈ ball (x : ℂ) r) : star z ∈ ball (x : ℂ) r := by
  have hs : star z-(x : ℂ) = star (z-x) := by simp
  simpa only [mem_ball,dist_eq_norm,hs,norm_star] using hz

theorem band_germLens_actual (P : Parameters) (D : Lenses) (I : Fin 9) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (upper : Bool) (j : ℕ) (t k : ℂ) (o : Offset P) {x r : ℝ}
    (hgeo : ∀ z ∈ ball (x : ℂ) r,
      (∀ k, ρ k = if z ∈ D.left then 1 else if z ∈ D.right then k else 0) ∧
      (z ∈ D.rowLeft ↔ 0 < z.im ∧ I = 1) ∧
      (z ∈ D.rowRight ↔ 0 < z.im ∧ I = 7) ∧ (z ∈ D.column ↔ 0 < z.im ∧ I = 4))
    {z : ℂ} (hz : z ∈ ball (x : ℂ) r) (hS : S z = Beta.sq z)
    (hside : if upper then 0 < z.im else z.im < 0) :
    lensMatrix P D j t k o z = germLens P I ρ S upper j t k o z := by
  have h := hgeo z hz
  have hs := hgeo (star z) (star_mem_ball_real hz)
  cases upper
  · change z.im < 0 at hside
    have hn : ¬0 < z.im := not_lt.mpr hside.le
    have hp : 0 < (star z).im := by simpa using neg_pos.mpr hside
    apply germLens_actual P D I ρ S false j t k o z hS (h.1 k)
    · simpa [hn] using h.2.1
    · simpa [hp,hside] using hs.2.1
    · simpa [hn] using h.2.2.1
    · simpa [hp,hside] using hs.2.2.1
    · simpa [hn] using h.2.2.2
    · simpa [hp,hside] using hs.2.2.2
  · change 0 < z.im at hside
    have hzneg : ¬z.im < 0 := not_lt.mpr hside.le
    have hn : ¬0 < (star z).im := by simp only [Complex.star_def,Complex.conj_im]; linarith
    apply germLens_actual P D I ρ S true j t k o z hS (h.1 k)
    · simpa [hside] using h.2.1
    · simpa [hn,hzneg] using hs.2.1
    · simpa [hside] using h.2.2.1
    · simpa [hn,hzneg] using hs.2.2.1
    · simpa [hside] using h.2.2.2
    · simpa [hn,hzneg] using hs.2.2.2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

