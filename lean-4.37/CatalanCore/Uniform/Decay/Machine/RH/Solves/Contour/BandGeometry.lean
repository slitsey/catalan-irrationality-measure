module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Neighborhood
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

noncomputable def bandCoupling (I : Fin 9) (k : ℂ) : ℂ := if I = 1 then 1 else if I = 7 then k else 0

theorem band_neighborhood {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses)
    (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 1 ∨ I = 4 ∨ I = 7) {x : ℝ} (hx : x ∈ C.interval I) :
    ∃ r > (0 : ℝ), ∀ z ∈ ball (x : ℂ) r,
      (∀ k, bandCoupling I k = if z ∈ D.left then 1 else if z ∈ D.right then k else 0) ∧
      (z ∈ D.rowLeft ↔ 0 < z.im ∧ I = 1) ∧
      (z ∈ D.rowRight ↔ 0 < z.im ∧ I = 7) ∧
      (z ∈ D.column ↔ 0 < z.im ∧ I = 4) := by
  have hnear : ∀ᶠ z in 𝓝 (x : ℂ),
      (∀ k, bandCoupling I k = if z ∈ D.left then 1 else if z ∈ D.right then k else 0) ∧
      (I ≠ 1 → z ∉ closure D.rowLeft) ∧ (I ≠ 7 → z ∉ closure D.rowRight) ∧
      (I ≠ 4 → z ∉ closure D.column) := by
    rcases hI with rfl | rfl | rfl
    · have hcl : (x : ℂ) ∈ closure D.rowLeft := (hD.rowLeft_trace x).mpr ⟨hx.1.le,hx.2.le⟩
      have hl := hD.rowLeft_in_first hcl
      have hr : (x : ℂ) ∉ closure D.rowRight := by
        rw [hD.rowRight_trace x]
        intro hh
        linarith [hh.1,C.order.2.2.2.2.2.2.1,hx.2]
      have hc : (x : ℂ) ∉ closure D.column := by
        rw [hD.column_trace x]
        intro hh
        linarith [hh.1,C.order.2.2.2.1,hx.2]
      filter_upwards [hD.open_left.mem_nhds hl,isClosed_closure.isOpen_compl.mem_nhds hr,
        isClosed_closure.isOpen_compl.mem_nhds hc] with z hl hr hc
      exact ⟨by simp [bandCoupling,hl],by simp,fun _ => hr,fun _ => hc⟩
    · have hcl : (x : ℂ) ∈ closure D.column := (hD.column_trace x).mpr ⟨hx.1.le,hx.2.le⟩
      have hfirst : (x : ℂ) ∉ closure D.left ∪ closure D.right :=
        fun hh => Set.disjoint_left.mp hD.column_outside_first hcl hh
      have hl : (x : ℂ) ∉ closure D.rowLeft := by
        rw [hD.rowLeft_trace x]
        intro hh
        linarith [hh.2,C.order.2.2.2.1,hx.1]
      have hr : (x : ℂ) ∉ closure D.rowRight := by
        rw [hD.rowRight_trace x]
        intro hh
        linarith [hh.1,C.order.2.2.2.2.2.2.1,C.order.2.2.2.2.2.1,hx.2]
      filter_upwards [(isClosed_closure.union isClosed_closure).isOpen_compl.mem_nhds hfirst,
        isClosed_closure.isOpen_compl.mem_nhds hl,isClosed_closure.isOpen_compl.mem_nhds hr] with z hf hl hr
      have hnl : z ∉ D.left := fun hh => hf (Or.inl (subset_closure hh))
      have hnr : z ∉ D.right := fun hh => hf (Or.inr (subset_closure hh))
      exact ⟨by simp [bandCoupling,hnl,hnr],fun _ => hl,fun _ => hr,by simp⟩
    · have hcl : (x : ℂ) ∈ closure D.rowRight := (hD.rowRight_trace x).mpr ⟨hx.1.le,hx.2.le⟩
      have hr := hD.rowRight_in_first hcl
      have hl : (x : ℂ) ∉ closure D.left := fun hh => Set.disjoint_left.mp hD.first_disjoint hh (subset_closure hr)
      have hrl : (x : ℂ) ∉ closure D.rowLeft := by
        rw [hD.rowLeft_trace x]
        intro hh
        linarith [hh.2,C.order.2.2.2.2.2.2.1,hx.1]
      have hc : (x : ℂ) ∉ closure D.column := by
        rw [hD.column_trace x]
        intro hh
        linarith [hh.2,C.order.2.2.2.2.2.1,C.order.2.2.2.2.2.2.1,hx.1]
      filter_upwards [hD.open_right.mem_nhds hr,isClosed_closure.isOpen_compl.mem_nhds hl,
        isClosed_closure.isOpen_compl.mem_nhds hrl,isClosed_closure.isOpen_compl.mem_nhds hc] with z hr hl hrl hc
      have hnl : z ∉ D.left := fun hh => hl (subset_closure hh)
      exact ⟨by simp [bandCoupling,hnl,hr],fun _ => hrl,by simp,fun _ => hc⟩
  have hcollar : ∃ s > (0 : ℝ), ∀ z ∈ ball (x : ℂ) s, 0 < z.im →
      (I = 1 → z ∈ D.rowLeft) ∧ (I = 7 → z ∈ D.rowRight) ∧ (I = 4 → z ∈ D.column) := by
    rcases hI with rfl | rfl | rfl
    · obtain ⟨s,hs,hsub⟩ := hD.rowLeft_collar x hx
      exact ⟨s,hs,fun z hz hi => ⟨fun _ => hsub ⟨hz,hi⟩,by simp,by simp⟩⟩
    · obtain ⟨s,hs,hsub⟩ := hD.column_collar x hx
      exact ⟨s,hs,fun z hz hi => ⟨by simp,by simp,fun _ => hsub ⟨hz,hi⟩⟩⟩
    · obtain ⟨s,hs,hsub⟩ := hD.rowRight_collar x hx
      exact ⟨s,hs,fun z hz hi => ⟨by simp,fun _ => hsub ⟨hz,hi⟩,by simp⟩⟩
  obtain ⟨s,hs,hcollar⟩ := hcollar
  obtain ⟨q,hq,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min q s,lt_min hq hs,?_⟩
  intro z hz
  have hqz := hsub (ball_subset_ball (min_le_left q s) hz)
  have hsz := ball_subset_ball (min_le_right q s) hz
  refine ⟨hqz.1,?_,?_,?_⟩
  · constructor
    · intro hm
      exact ⟨hD.rowLeft_upper hm,by by_contra hi; exact hqz.2.1 hi (subset_closure hm)⟩
    · rintro ⟨hi,hI⟩
      exact (hcollar z hsz hi).1 hI
  · constructor
    · intro hm
      exact ⟨hD.rowRight_upper hm,by by_contra hi; exact hqz.2.2.1 hi (subset_closure hm)⟩
    · rintro ⟨hi,hI⟩
      exact (hcollar z hsz hi).2.1 hI
  · constructor
    · intro hm
      exact ⟨hD.column_upper hm,by by_contra hi; exact hqz.2.2.2 hi (subset_closure hm)⟩
    · rintro ⟨hi,hI⟩
      exact (hcollar z hsz hi).2.2 hI

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
