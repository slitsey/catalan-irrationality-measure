module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Neighborhood
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem nonband_openings_neighborhood {P : Parameters} (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) {I : Fin 9} (h1 : I ≠ 1) (h4 : I ≠ 4) (h7 : I ≠ 7)
    {x : ℝ} (hx : x ∈ C.interval I) :
    ∃ r > (0 : ℝ), ∀ z ∈ ball (x : ℂ) r,
      z ∉ closure D.rowLeft ∧ z ∉ closure D.rowRight ∧ z ∉ closure D.column := by
  have hl : (x : ℂ) ∉ closure D.rowLeft := by
    rw [hD.rowLeft_trace x]
    intro hh
    rcases C.order with ⟨a,b,c,d,e,f,g,h⟩
    fin_cases I <;> simp_all [Ends.interval] <;> linarith
  have hr : (x : ℂ) ∉ closure D.rowRight := by
    rw [hD.rowRight_trace x]
    intro hh
    rcases C.order with ⟨a,b,c,d,e,f,g,h⟩
    fin_cases I <;> simp_all [Ends.interval] <;> linarith
  have hc : (x : ℂ) ∉ closure D.column := by
    rw [hD.column_trace x]
    intro hh
    rcases C.order with ⟨a,b,c,d,e,f,g,h⟩
    fin_cases I <;> simp_all [Ends.interval] <;> linarith
  have hn : ∀ᶠ z in 𝓝 (x : ℂ), z ∉ closure D.rowLeft ∧ z ∉ closure D.rowRight ∧ z ∉ closure D.column := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hl,isClosed_closure.isOpen_compl.mem_nhds hr,
      isClosed_closure.isOpen_compl.mem_nhds hc] with z hl hr hc
    exact ⟨hl,hr,hc⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨r,hr,fun z hz => hs hz⟩

theorem saturated_first_neighborhood {P : Parameters} (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) {x : ℝ} (hx : x ∈ C.interval 2) :
    ∀ᶠ z in 𝓝 (x : ℂ), z ∈ D.left := by
  obtain ⟨xL,hxL,htrace,hnegative,hclosed⟩ := hD.left_trace
  have hxl : xL < x := by linarith [C.order.1,hx.1]
  exact hD.open_left.mem_nhds ((htrace x).mpr ⟨hxl,hx.2⟩)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
