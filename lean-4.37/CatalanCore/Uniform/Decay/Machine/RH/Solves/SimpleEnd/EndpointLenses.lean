module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpeningPhase

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

def firstLensRegion (D : Lenses) (k : Fin 6) (z : ℂ) : Prop :=
  if k = 0 then z ∈ D.left ∧ z ∉ closure D.right
  else if k = 1 then z ∉ closure D.right
  else if k = 4 ∨ k = 5 then z ∈ D.right ∧ z ∉ closure D.left
  else z ∉ closure D.left ∧ z ∉ closure D.right

theorem endpoint_first_lenses {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) :
    ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), firstLensRegion D k z := by
  have hL : (C.uL : ℂ) ∈ D.left := hD.rowLeft_in_first
    ((hD.rowLeft_trace C.uL).mpr ⟨le_rfl,C.order.1.le⟩)
  have hR₁ : (C.m₁ : ℂ) ∈ D.right := hD.rowRight_in_first
    ((hD.rowRight_trace C.m₁).mpr ⟨le_rfl,C.order.2.2.2.2.2.2.2.le⟩)
  have hR₂ : (C.m₂ : ℂ) ∈ D.right := hD.rowRight_in_first
    ((hD.rowRight_trace C.m₂).mpr ⟨C.order.2.2.2.2.2.2.2.le,le_rfl⟩)
  have hLR {z : ℂ} (hz : z ∈ D.left) : z ∉ closure D.right :=
    fun h => disjoint_left.mp hD.first_disjoint (subset_closure hz) h
  have hRL {z : ℂ} (hz : z ∈ D.right) : z ∉ closure D.left :=
    fun h => disjoint_left.mp hD.first_disjoint h (subset_closure hz)
  have hC (x : ℝ) (hx : x ∈ Icc C.s₁ C.s₂) :
      (x : ℂ) ∉ closure D.left ∧ (x : ℂ) ∉ closure D.right := by
    have h := disjoint_left.mp hD.column_outside_first ((hD.column_trace x).mpr hx)
    exact ⟨fun hh => h (Or.inl hh),fun hh => h (Or.inr hh)⟩
  have hcb : (C.cb : ℂ) ∉ closure D.right := by
    intro h
    exact disjoint_left.mp hD.right_free h
      ⟨C.cb,⟨le_rfl,by linarith [C.order.2.2.1]⟩,rfl⟩
  have hUL := hD.open_left.mem_nhds hL
  have hUR₁ := hD.open_right.mem_nhds hR₁
  have hUR₂ := hD.open_right.mem_nhds hR₂
  have hnot (z : ℂ) {U : Set ℂ} (hz : z ∉ closure U) : ∀ᶠ w in 𝓝 z, w ∉ closure U :=
    isClosed_closure.isOpen_compl.mem_nhds hz
  fin_cases k
  · filter_upwards [hUL,hnot _ (hLR hL)] with z hz hzR
    exact ⟨hz,hzR⟩
  · exact hnot _ hcb
  · filter_upwards [hnot _ (hC C.s₁ ⟨le_rfl,C.order.2.2.2.2.1.le⟩).1,
      hnot _ (hC C.s₁ ⟨le_rfl,C.order.2.2.2.2.1.le⟩).2] with z hzL hzR
    exact ⟨hzL,hzR⟩
  · filter_upwards [hnot _ (hC C.s₂ ⟨C.order.2.2.2.2.1.le,le_rfl⟩).1,
      hnot _ (hC C.s₂ ⟨C.order.2.2.2.2.1.le,le_rfl⟩).2] with z hzL hzR
    exact ⟨hzL,hzR⟩
  · filter_upwards [hUR₁,hnot _ (hRL hR₁)] with z hz hzL
    exact ⟨hz,hzL⟩
  · filter_upwards [hUR₂,hnot _ (hRL hR₂)] with z hz hzL
    exact ⟨hz,hzL⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
