module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperFirstLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Neighborhood
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem upper_left_frontier_chart {P : Parameters} (hP : Admissible P) (C : Curve P) (δ : ℝ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : 0 < z.im) (hfront : z ∈ frontier D.left) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (FrozenLocal P C δ D U) := by
  have hcl : z ∈ closure D.left := frontier_subset_closure hfront
  have hnl : z ∉ D.left := by
    have hh := hfront
    rw [frontier,hD.open_left.interior_eq] at hh
    exact hh.2
  have hnr : z ∉ closure D.right := fun hr => Set.disjoint_left.mp hD.first_disjoint hcl hr
  have hnrl : z ∉ closure D.rowLeft := fun hr => hnl (hD.rowLeft_in_first hr)
  have hnrr : z ∉ closure D.rowRight := fun hr => hnr (subset_closure (hD.rowRight_in_first hr))
  have hnc : z ∉ closure D.column := fun hc => Set.disjoint_left.mp hD.column_outside_first hc (Or.inl hcl)
  have hnear : {w : ℂ | 0 < w.im ∧ C.lensPhase w < 0 ∧ w ∉ closure D.right ∧
      w ∉ closure D.rowLeft ∧ w ∉ closure D.rowRight ∧ w ∉ closure D.column} ∈ 𝓝 z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
      (lensPhase_continuousAt_upper C hz).eventually (Iio_mem_nhds (hD.left_sign z hfront hz)),
      isClosed_closure.isOpen_compl.mem_nhds hnr,isClosed_closure.isOpen_compl.mem_nhds hnrl,
      isClosed_closure.isOpen_compl.mem_nhds hnrr,isClosed_closure.isOpen_compl.mem_nhds hnc] with w hu hp hr hrl hrr hc
    exact ⟨hu,hp,hr,hrl,hrr,hc⟩
  obtain ⟨U,hzU,hU,hs,hUi⟩ := bounded_ball_subset hnear
  refine ⟨U,hzU,⟨local_upper_first_left hP C δ D U D.left hU
    (fun w hw => (hs hw).1) hUi (fun w hw => (hs hw).2.1) ?_⟩⟩
  intro j t k o w hw
  obtain ⟨hu,hp,hr,hrl,hrr,hc⟩ := hs hw
  exact upper_lens_first_left C D hD j t k o hu
    (fun hh => hr (subset_closure hh)) (fun hh => hrl (subset_closure hh))
    (fun hh => hrr (subset_closure hh)) (fun hh => hc (subset_closure hh))

theorem upper_right_frontier_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : 0 < z.im) (hfront : z ∈ frontier D.right) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (FrozenLocal P C δ D U) := by
  have hcl : z ∈ closure D.right := frontier_subset_closure hfront
  have hnr : z ∉ D.right := by
    have hh := hfront
    rw [frontier,hD.open_right.interior_eq] at hh
    exact hh.2
  have hnl : z ∉ closure D.left := fun hl => Set.disjoint_left.mp hD.first_disjoint hl hcl
  have hnrl : z ∉ closure D.rowLeft := fun hr => hnl (subset_closure (hD.rowLeft_in_first hr))
  have hnrr : z ∉ closure D.rowRight := fun hr => hnr (hD.rowRight_in_first hr)
  have hnc : z ∉ closure D.column := fun hc => Set.disjoint_left.mp hD.column_outside_first hc (Or.inr hcl)
  have hnear : {w : ℂ | 0 < w.im ∧ C.lensPhase w < δ/(2*P.n0) ∧ w ∉ closure D.left ∧
      w ∉ closure D.rowLeft ∧ w ∉ closure D.rowRight ∧ w ∉ closure D.column} ∈ 𝓝 z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
      (lensPhase_continuousAt_upper C hz).eventually (Iio_mem_nhds (hD.right_sign z hfront hz.le)),
      isClosed_closure.isOpen_compl.mem_nhds hnl,isClosed_closure.isOpen_compl.mem_nhds hnrl,
      isClosed_closure.isOpen_compl.mem_nhds hnrr,isClosed_closure.isOpen_compl.mem_nhds hnc] with w hu hp hl hrl hrr hc
    exact ⟨hu,hp,hl,hrl,hrr,hc⟩
  obtain ⟨U,hzU,hU,hs,hUi⟩ := bounded_ball_subset hnear
  refine ⟨U,hzU,⟨local_upper_first_right hP C hδ D U D.right hU
    (fun w hw => (hs hw).1) hUi (fun w hw => (hs hw).2.1.le) ?_⟩⟩
  intro j t k o w hw
  obtain ⟨hu,hp,hl,hrl,hrr,hc⟩ := hs hw
  exact upper_lens_first_right C D hD j t k o hu
    (fun hh => hl (subset_closure hh)) (fun hh => hrl (subset_closure hh))
    (fun hh => hrr (subset_closure hh)) (fun hh => hc (subset_closure hh))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

