module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Neighborhood
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem upper_rowLeft_chart {P : Parameters} (hP : Admissible P) (C : Curve P) (δ : ℝ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : 0 < z.im) (hcl : z ∈ closure D.rowLeft) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (FrozenLocal P C δ D U) := by
  have hleft := hD.rowLeft_in_first hcl
  have h01 : Disjoint (closure D.rowLeft) (closure D.rowRight) := by
    simpa using hD.bands_disjoint (show (0 : Fin 3) ≠ 1 by norm_num)
  have h02 : Disjoint (closure D.rowLeft) (closure D.column) := by
    simpa using hD.bands_disjoint (show (0 : Fin 3) ≠ 2 by norm_num)
  have hnr : z ∉ closure D.rowRight := fun hh => Set.disjoint_left.mp h01 hcl hh
  have hnc : z ∉ closure D.column := fun hh => Set.disjoint_left.mp h02 hcl hh
  have he0 : C.uL ≠ 0 := by linarith [C.order.1]
  have he1 : C.uL ≠ 1 := by linarith [C.order.1]
  have hbase : C.rowPhase C.uL = 0 := C.g_row C.uL (Or.inl rfl)
  have hnear : {w : ℂ | 0 < w.im ∧ w ∈ D.left ∧ 0 < bandPhase C 0 2 C.uL w ∧
      w ∉ closure D.rowRight ∧ w ∉ closure D.column} ∈ 𝓝 z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
      hD.open_left.mem_nhds hleft,
      (row_band_phase_continuousAt hP C C.uL he0 he1 C.end_uL.1 hbase hz).eventually (Ioi_mem_nhds (hD.rowLeft_positive z hcl hz)),
      isClosed_closure.isOpen_compl.mem_nhds hnr,isClosed_closure.isOpen_compl.mem_nhds hnc] with w hu hl hp hr hc
    exact ⟨hu,hl,hp,hr,hc⟩
  obtain ⟨U,hzU,hU,hs,hUi⟩ := bounded_ball_subset hnear
  refine ⟨U,hzU,⟨local_upper_row hP C δ D U D.rowLeft hU (fun w hw => (hs hw).1) hUi
    C.uL he0 he1 C.end_uL.1 hbase (fun w hw => (hs hw).2.2.1) false (fun _ => 1) ?_⟩⟩
  intro j t k o w hw
  obtain ⟨hu,hl,hp,hr,hc⟩ := hs hw
  simpa using upper_lens_row_left C D hD j t k o hu hl
    (fun hh => hr (subset_closure hh)) (fun hh => hc (subset_closure hh))

theorem upper_rowRight_chart {P : Parameters} (hP : Admissible P) (C : Curve P) (δ : ℝ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : 0 < z.im) (hcl : z ∈ closure D.rowRight) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (FrozenLocal P C δ D U) := by
  have hright := hD.rowRight_in_first hcl
  have h10 : Disjoint (closure D.rowRight) (closure D.rowLeft) := by
    simpa using hD.bands_disjoint (show (1 : Fin 3) ≠ 0 by norm_num)
  have h12 : Disjoint (closure D.rowRight) (closure D.column) := by
    simpa using hD.bands_disjoint (show (1 : Fin 3) ≠ 2 by norm_num)
  have hnl : z ∉ closure D.left := fun hh => Set.disjoint_left.mp hD.first_disjoint hh (subset_closure hright)
  have hnrl : z ∉ closure D.rowLeft := fun hh => Set.disjoint_left.mp h10 hcl hh
  have hnc : z ∉ closure D.column := fun hh => Set.disjoint_left.mp h12 hcl hh
  have he0 : C.m₁ ≠ 0 := by linarith [C.order.2.2.2.2.2.2.1]
  have he1 : C.m₁ ≠ 1 := ne_of_gt C.order.2.2.2.2.2.2.1
  have hbase : C.rowPhase C.m₁ = 0 := C.rowPhase_eq_zero_right_closed hP C.m₁ ⟨le_rfl,C.order.2.2.2.2.2.2.2.le⟩
  have hnear : {w : ℂ | 0 < w.im ∧ w ∈ D.right ∧ 0 < bandPhase C 0 2 C.m₁ w ∧
      w ∉ closure D.left ∧ w ∉ closure D.rowLeft ∧ w ∉ closure D.column} ∈ 𝓝 z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
      hD.open_right.mem_nhds hright,
      (row_band_phase_continuousAt hP C C.m₁ he0 he1 C.end_m₁.1 hbase hz).eventually (Ioi_mem_nhds (hD.rowRight_positive z hcl hz)),
      isClosed_closure.isOpen_compl.mem_nhds hnl,isClosed_closure.isOpen_compl.mem_nhds hnrl,
      isClosed_closure.isOpen_compl.mem_nhds hnc] with w hu hr hp hl hrl hc
    exact ⟨hu,hr,hp,hl,hrl,hc⟩
  obtain ⟨U,hzU,hU,hs,hUi⟩ := bounded_ball_subset hnear
  refine ⟨U,hzU,⟨local_upper_row hP C δ D U D.rowRight hU (fun w hw => (hs hw).1) hUi
    C.m₁ he0 he1 C.end_m₁.1 hbase (fun w hw => (hs hw).2.2.1) true (fun k => k) ?_⟩⟩
  intro j t k o w hw
  obtain ⟨hu,hr,hp,hl,hrl,hc⟩ := hs hw
  exact upper_lens_row_right C D hD j t k o hu
    (fun hh => hl (subset_closure hh)) hr (fun hh => hrl (subset_closure hh)) (fun hh => hc (subset_closure hh))

theorem upper_column_chart {P : Parameters} (hP : Admissible P) (C : Curve P) (δ : ℝ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : 0 < z.im) (hcl : z ∈ closure D.column) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (FrozenLocal P C δ D U) := by
  have h20 : Disjoint (closure D.column) (closure D.rowLeft) := by
    simpa using hD.bands_disjoint (show (2 : Fin 3) ≠ 0 by norm_num)
  have h21 : Disjoint (closure D.column) (closure D.rowRight) := by
    simpa using hD.bands_disjoint (show (2 : Fin 3) ≠ 1 by norm_num)
  have hnl : z ∉ closure D.left := fun hh => Set.disjoint_left.mp hD.column_outside_first hcl (Or.inl hh)
  have hnr : z ∉ closure D.right := fun hh => Set.disjoint_left.mp hD.column_outside_first hcl (Or.inr hh)
  have hnrl : z ∉ closure D.rowLeft := fun hh => Set.disjoint_left.mp h20 hcl hh
  have hnrr : z ∉ closure D.rowRight := fun hh => Set.disjoint_left.mp h21 hcl hh
  have he : C.s₁ ∈ Ioo (0 : ℝ) 1 := ⟨C.order.2.2.2.1,lt_trans C.order.2.2.2.2.1 C.order.2.2.2.2.2.1⟩
  have hbase : C.colPhase C.s₁ = 0 := C.colPhase_eq_zero_on_band C.s₁ ⟨le_rfl,C.order.2.2.2.2.1.le⟩
  have hnear : {w : ℂ | 0 < w.im ∧ 0 < bandPhase C 2 3 C.s₁ w ∧ w ∉ closure D.left ∧
      w ∉ closure D.right ∧ w ∉ closure D.rowLeft ∧ w ∉ closure D.rowRight} ∈ 𝓝 z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
      (column_band_phase_continuousAt hP C C.s₁ he C.end_s₁.1 hbase hz).eventually (Ioi_mem_nhds (hD.column_positive z hcl hz)),
      isClosed_closure.isOpen_compl.mem_nhds hnl,isClosed_closure.isOpen_compl.mem_nhds hnr,
      isClosed_closure.isOpen_compl.mem_nhds hnrl,isClosed_closure.isOpen_compl.mem_nhds hnrr] with w hu hp hl hr hrl hrr
    exact ⟨hu,hp,hl,hr,hrl,hrr⟩
  obtain ⟨U,hzU,hU,hs,hUi⟩ := bounded_ball_subset hnear
  refine ⟨U,hzU,⟨local_upper_column hP C δ D U D.column hU (fun w hw => (hs hw).1) hUi
    C.s₁ he C.end_s₁.1 hbase (fun w hw => (hs hw).2.1) (fun _ => 0) ?_⟩⟩
  intro j t k o w hw
  obtain ⟨hu,hp,hl,hr,hrl,hrr⟩ := hs hw
  simpa using upper_lens_column C D hD j t k o hu (fun hh => hl (subset_closure hh))
    (fun hh => hr (subset_closure hh)) (fun hh => hrl (subset_closure hh)) (fun hh => hrr (subset_closure hh))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
