module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperFrontier
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperBandCharts
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem upper_frozen_chart {P : Parameters} (C : Curve P) (δ : ℝ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : 0 < z.im)
    (hlf : z ∉ frontier D.left) (hrf : z ∉ frontier D.right)
    (hrl : z ∉ closure D.rowLeft) (hrr : z ∉ closure D.rowRight) (hc : z ∉ closure D.column) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (FrozenLocal P C δ D U) := by
  have hnear : {w : ℂ | 0 < w.im ∧ w ∉ closure D.rowLeft ∧ w ∉ closure D.rowRight ∧
      w ∉ closure D.column ∧ (w ∈ D.left ↔ z ∈ D.left) ∧ (w ∈ D.right ↔ z ∈ D.right)} ∈ 𝓝 z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
      isClosed_closure.isOpen_compl.mem_nhds hrl,isClosed_closure.isOpen_compl.mem_nhds hrr,
      isClosed_closure.isOpen_compl.mem_nhds hc,stable_membership hD.open_left z hlf,
      stable_membership hD.open_right z hrf] with w hu hrl hrr hc hl hr
    exact ⟨hu,hrl,hrr,hc,hl,hr⟩
  obtain ⟨U,hzU,hU,hs,hUi⟩ := bounded_ball_subset hnear
  let ρ : ℂ → ℂ := fun k => if z ∈ D.left then 1 else if z ∈ D.right then k else 0
  refine ⟨U,hzU,⟨frozen_local_with_opening C δ D U hU (fun w hw => ne_of_gt (hs hw).1) hUi
    ρ 1 0 (by norm_num) (fun _ _ _ _ _ => 0) ?_ ?_⟩⟩
  · intro j t k o w hw
    obtain ⟨hu,hrl,hrr,hc,hl,hr⟩ := hs hw
    have hrl' : w ∉ D.rowLeft := fun hh => hrl (subset_closure hh)
    have hrr' : w ∉ D.rowRight := fun hh => hrr (subset_closure hh)
    have hc' : w ∉ D.column := fun hh => hc (subset_closure hh)
    simp [lensMatrix,upper_signedOpening hD.rowLeft_upper hu,upper_signedOpening hD.rowRight_upper hu,
      upper_signedOpening hD.column_upper hu,hrl',hrr',hc',hl,hr,ρ]
  · intro K hK hKU ε hε
    apply Eventually.of_forall
    intro j t ht k hk o w hw him
    simpa using hε.le

theorem upper_frozen_contour_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : 0 < z.im) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (FrozenLocal P C δ D U) := by
  by_cases hl : z ∈ frontier D.left
  · exact upper_left_frontier_chart hP C δ D hD z hz hl
  by_cases hr : z ∈ frontier D.right
  · exact upper_right_frontier_chart hP C hδ D hD z hz hr
  by_cases hrl : z ∈ closure D.rowLeft
  · exact upper_rowLeft_chart hP C δ D hD z hz hrl
  by_cases hrr : z ∈ closure D.rowRight
  · exact upper_rowRight_chart hP C δ D hD z hz hrr
  by_cases hc : z ∈ closure D.column
  · exact upper_column_chart hP C δ D hD z hz hc
  exact upper_frozen_chart C δ D hD z hz hl hr hrl hrr hc

theorem upper_contour_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : 0 < z.im) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨U,hzU,⟨A⟩⟩ := upper_frozen_contour_chart hP C hδ D hD z hz
  exact ⟨U,hzU,⟨A.chart⟩⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
