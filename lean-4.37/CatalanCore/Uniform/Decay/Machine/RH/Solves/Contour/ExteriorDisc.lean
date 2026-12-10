module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.NonbandGeometry
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

noncomputable def exteriorLenses (D : Lenses) (I : Fin 9) : Lenses where
  left := if I = 0 then univ else ∅
  right := if I = 0 then ∅ else univ
  rowLeft := D.rowLeft
  rowRight := D.rowRight
  column := D.column

noncomputable def exteriorCoupling (I : Fin 9) (k : ℂ) : ℂ := if I = 0 then 1 else k

theorem exterior_disc {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses) (hD : D.Adapted C δ)
    {I : Fin 9} (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ} (hx : x ∈ C.interval I)
    (hxmark : (x : ℂ) ∉ marked C) :
    ∃ X : PrimitiveDisc C I x, Nonempty (BandDisc X (exteriorLenses D I)) := by
  have h1 : I ≠ 1 := by rcases hI with rfl | rfl | rfl <;> norm_num
  have h4 : I ≠ 4 := by rcases hI with rfl | rfl | rfl <;> norm_num
  have h7 : I ≠ 7 := by rcases hI with rfl | rfl | rfl <;> norm_num
  obtain ⟨r,hr,hs⟩ := nonband_openings_neighborhood C D hD h1 h4 h7 hx
  apply disc_of_lens_geometry C (exteriorLenses D I) (exteriorCoupling I) hx hxmark r hr
  intro z hz
  obtain ⟨hl,hr,hc⟩ := hs z hz
  have hl' : z ∉ D.rowLeft := fun h => hl (subset_closure h)
  have hr' : z ∉ D.rowRight := fun h => hr (subset_closure h)
  have hc' : z ∉ D.column := fun h => hc (subset_closure h)
  by_cases hi : I = 0 <;> simp [exteriorLenses,exteriorCoupling,hi,h1,h4,h7,hl',hr',hc']

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
