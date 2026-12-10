module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.NonbandGeometry
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem saturated_disc {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses) (hD : D.Adapted C δ)
    {x : ℝ} (hx : x ∈ C.interval 2) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ X : PrimitiveDisc C 2 x, Nonempty (BandDisc X D) := by
  obtain ⟨rO,hrO,hO⟩ := nonband_openings_neighborhood C D hD
    (show (2 : Fin 9) ≠ 1 by norm_num) (show (2 : Fin 9) ≠ 4 by norm_num) (show (2 : Fin 9) ≠ 7 by norm_num) hx
  have hn : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ D.left ∧ z ∈ ball (x : ℂ) rO := by
    filter_upwards [saturated_first_neighborhood C D hD hx,ball_mem_nhds (x : ℂ) hrO] with z hl hO
    exact ⟨hl,hO⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  apply disc_of_lens_geometry C D (fun _ => 1) hx hxmark r hr
  intro z hz
  have hl := (hs hz).1
  obtain ⟨hrl,hrr,hc⟩ := hO z (hs hz).2
  have hrl' : z ∉ D.rowLeft := fun h => hrl (subset_closure h)
  have hrr' : z ∉ D.rowRight := fun h => hrr (subset_closure h)
  have hc' : z ∉ D.column := fun h => hc (subset_closure h)
  simp [hl,hrl',hrr',hc']

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
