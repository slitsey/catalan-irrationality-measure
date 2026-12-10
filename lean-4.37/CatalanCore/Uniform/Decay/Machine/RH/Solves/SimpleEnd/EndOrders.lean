module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndpointOrder
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.WeightedModel
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.DiscGeometry

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem place_active_entry_bound (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (A B : Mat2)
    (r a : Fin 4) (b : Fin 2) (ha : e a = Sum.inl b) : ‖place e A B r a‖ ≤ ‖A‖ := by
  change ‖(Matrix.fromBlocks A 0 0 B) (e r) (e a)‖ ≤ ‖A‖
  rw [ha]
  cases e r with
  | inl i => exact Matrix.norm_apply_le_linfty_opNorm A i b
  | inr i => simp [Matrix.fromBlocks]

theorem place_passive_entry_bound (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (A B : Mat2)
    (r a : Fin 4) (b : Fin 2) (ha : e a = Sum.inr b) : ‖place e A B r a‖ ≤ ‖B‖ := by
  change ‖(Matrix.fromBlocks A 0 0 B) (e r) (e a)‖ ≤ ‖B‖
  rw [ha]
  cases e r with
  | inl i => simp [Matrix.fromBlocks]
  | inr i => exact Matrix.norm_apply_le_linfty_opNorm B i b

theorem placement_active_iff (k : Fin 6) (a : Fin 4) :
    (∃ b : Fin 2, sheetPlacement k a = Sum.inl b) ↔ a = activeSecond k ∨ a = activeFirst k := by
  fin_cases k <;> fin_cases a <;>
    norm_num [sheetPlacement,activeSecond,activeFirst,finSumFinEquiv,Fin.addCases,Equiv.swap_apply_def]

theorem modelAt_passive_bound (k : Fin 6) (κ : ℂ) (f w d₀ d₁ : ℂ → ℂ) (z : ℂ)
    (r a : Fin 4) (b : Fin 2) (ha : sheetPlacement k a = Sum.inr b) :
    ‖modelAt k κ f w d₀ d₁ z r a‖ ≤ max ‖spectatorUpper κ k‖ ‖spectatorLower κ k‖ := by
  unfold modelAt
  split_ifs
  · exact (place_passive_entry_bound _ _ _ r a b ha).trans (le_max_left _ _)
  · exact (place_passive_entry_bound _ _ _ r a b ha).trans (le_max_right _ _)

set_option maxHeartbeats 600000 in
theorem modelAt_active_order (k : Fin 6) (κ : ℂ) {f w d₀ d₁ : ℂ → ℂ} {e : ℂ}
    (hf : AnalyticAt ℂ f e) (hfe : f e = 0) (hdf : deriv f e ≠ 0)
    (hw : AnalyticAt ℂ w e) (h₀ : AnalyticAt ℂ d₀ e) (h₁ : AnalyticAt ℂ d₁ e)
    (r a : Fin 4) (ha : a = activeSecond k ∨ a = activeFirst k) :
    (fun z => modelAt k κ f w d₀ d₁ z r a) =O[𝓝 e] (fun z => ‖z-e‖ ^ (-1/4 : ℝ)) := by
  obtain ⟨b,hb⟩ := (placement_active_iff k a).mpr ha
  obtain ⟨A,hA⟩ := (modelCore_order hf hfe hdf).bound
  obtain ⟨hu,hl⟩ := endpoint_gauge_analytic k κ hw h₀ h₁
  let B := ‖upperGauge k κ (w e) (d₀ e) (d₁ e)‖+‖lowerGauge k κ (w e) (d₀ e) (d₁ e)‖+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hU : ‖upperGauge k κ (w e) (d₀ e) (d₁ e)‖ < B := by dsimp [B]; linarith [norm_nonneg (lowerGauge k κ (w e) (d₀ e) (d₁ e))]
  have hL : ‖lowerGauge k κ (w e) (d₀ e) (d₁ e)‖ < B := by dsimp [B]; linarith [norm_nonneg (upperGauge k κ (w e) (d₀ e) (d₁ e))]
  have hUnear := hu.continuousAt.norm.eventually (gt_mem_nhds hU)
  have hLnear := hl.continuousAt.norm.eventually (gt_mem_nhds hL)
  apply Asymptotics.IsBigO.of_bound (max A 0*B)
  filter_upwards [hA,hUnear,hLnear] with z hzA hzU hzL
  have hc : ‖modelCore (f z)‖ ≤ max A 0*‖‖z-e‖ ^ (-1/4 : ℝ)‖ :=
    hzA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have he : ‖modelAt k κ f w d₀ d₁ z r a‖ ≤ ‖modelCore (f z)‖*B := by
    unfold modelAt
    split_ifs
    · exact (place_active_entry_bound _ _ _ r a b hb).trans
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hzU.le (norm_nonneg _)))
    · exact (place_active_entry_bound _ _ _ r a b hb).trans
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hzL.le (norm_nonneg _)))
  exact he.trans ((mul_le_mul_of_nonneg_right hc hB).trans_eq (by ring))

theorem endOrder_marked {P : Parameters} (C : Curve P) {p : ℝ × (Fin 4 → ℝ)}
    (hp : p ∈ C.endOrder) : (p.1 : ℂ) ∈ marked C := by
  simp only [Ends.endOrder,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [marked]

set_option maxHeartbeats 1200000 in
theorem endOrder_at_simple {P : Parameters} (C : Curve P) (k : Fin 6) {p : ℝ × (Fin 4 → ℝ)}
    (hp : p ∈ C.endOrder) (he : p.1 = endpointCentre C k) (a : Fin 4) :
    p.2 a = if a = activeSecond k ∨ a = activeFirst k then (-1/4 : ℝ) else 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
  simp only [Ends.endOrder,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals fin_cases k <;> fin_cases a <;>
    norm_num [endpointCentre,activeSecond,activeFirst] at * <;> linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

