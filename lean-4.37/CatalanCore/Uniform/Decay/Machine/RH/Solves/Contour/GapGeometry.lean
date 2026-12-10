module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandGeometry
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem gap_neighborhood {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses)
    (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 3 ∨ I = 5) {x : ℝ} (hx : x ∈ C.interval I) :
    ∃ r > (0 : ℝ), ∀ z ∈ ball (x : ℂ) r,
      (∀ k, bandCoupling I k = if z ∈ D.left then 1 else if z ∈ D.right then k else 0) ∧
      (z ∈ D.rowLeft ↔ 0 < z.im ∧ I = 1) ∧
      (z ∈ D.rowRight ↔ 0 < z.im ∧ I = 7) ∧ (z ∈ D.column ↔ 0 < z.im ∧ I = 4) := by
  have hcb : C.cb < x := by rcases hI with rfl | rfl <;> linarith [hx.1,C.order.2.2.1,C.order.2.2.2.1,C.order.2.2.2.2.1]
  have hx1 : x < 1 := by rcases hI with rfl | rfl <;> linarith [hx.2,C.order.2.2.2.2.1,C.order.2.2.2.2.2.1]
  have hl : (x : ℂ) ∉ closure D.left := fun hh =>
    Set.disjoint_left.mp hD.left_free hh ⟨x,⟨hcb,hx1⟩,rfl⟩
  have hr : (x : ℂ) ∉ closure D.right := fun hh =>
    Set.disjoint_left.mp hD.right_free hh ⟨x,⟨hcb.le,hx1.le⟩,rfl⟩
  have hrl : (x : ℂ) ∉ closure D.rowLeft := by
    rw [hD.rowLeft_trace x]
    intro hh
    linarith [hh.2,hcb,C.order.2.1]
  have hrr : (x : ℂ) ∉ closure D.rowRight := by
    rw [hD.rowRight_trace x]
    intro hh
    linarith [hh.1,hx1,C.order.2.2.2.2.2.2.1]
  have hc : (x : ℂ) ∉ closure D.column := by
    rw [hD.column_trace x]
    intro hh
    rcases hI with rfl | rfl <;> linarith [hx.1,hx.2,hh.1,hh.2]
  have hn : ∀ᶠ z in 𝓝 (x : ℂ), z ∉ closure D.left ∧ z ∉ closure D.right ∧
      z ∉ closure D.rowLeft ∧ z ∉ closure D.rowRight ∧ z ∉ closure D.column := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hl,isClosed_closure.isOpen_compl.mem_nhds hr,
      isClosed_closure.isOpen_compl.mem_nhds hrl,isClosed_closure.isOpen_compl.mem_nhds hrr,
      isClosed_closure.isOpen_compl.mem_nhds hc] with z hl hr hrl hrr hc
    exact ⟨hl,hr,hrl,hrr,hc⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r,hr,?_⟩
  intro z hz
  obtain ⟨hl,hr,hrl,hrr,hc⟩ := hs hz
  have hl' : z ∉ D.left := fun h => hl (subset_closure h)
  have hr' : z ∉ D.right := fun h => hr (subset_closure h)
  have hrl' : z ∉ D.rowLeft := fun h => hrl (subset_closure h)
  have hrr' : z ∉ D.rowRight := fun h => hrr (subset_closure h)
  have hc' : z ∉ D.column := fun h => hc (subset_closure h)
  rcases hI with rfl | rfl <;> simp [bandCoupling,hl',hr',hrl',hrr',hc']

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
