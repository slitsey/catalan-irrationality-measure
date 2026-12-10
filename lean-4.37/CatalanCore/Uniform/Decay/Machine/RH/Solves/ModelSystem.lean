module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelTransitions
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.RealBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

theorem Charts.U_subset_large {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (i : Fin X.count) : X.cover.U i ⊆ X.large i :=
  fun _ hz => X.subordinate i (subset_closure hz)

theorem Charts.overlap_subset {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (i j : Fin X.count) :
    closure (X.cover.U i ∩ X.cover.U j) ⊆ X.large i ∩ X.large j := by
  intro z hz
  exact ⟨X.subordinate i (closure_mono inter_subset_left hz),
    X.subordinate j (closure_mono inter_subset_right hz)⟩

theorem Charts.overlap_avoids_marked {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {i j : Fin X.count} (hij : i ≠ j) :
    ∀ z ∈ X.large i ∩ X.large j, z ∉ marked C := by
  intro z hz hm
  exact hij (X.marked_unique z hm i j hz.1 hz.2)

theorem Charts.overlap_compact {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {i j : Fin X.count} (hij : i ≠ j) :
    IsCompact (closure (X.cover.U i ∩ X.cover.U j)) := by
  by_cases hi : i = X.cover.top
  · have hj : j ≠ X.cover.top := fun h => hij (hi.trans h.symm)
    exact ((X.bounded j hj).subset inter_subset_right).isCompact_closure
  · exact ((X.bounded i hi).subset inter_subset_left).isCompact_closure

/-- The chart limits define an actual holomorphic transition system. -/
theorem Charts.model_transition {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) :
    ∃ T : Transition X.cover 4, ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹ := by
  classical
  let Q : Fin X.count → Fin X.count → ℂ → Mat := fun i j z =>
    if i = j then 1 else modelRatio (X.chart i) (X.chart j) κ t o parity z
  have hunit : ∀ i, ∀ z ∈ X.cover.U i, z.im ≠ 0 → IsUnit ((X.chart i).M κ t o parity z) := by
    intro i z hz him
    exact (X.chart i).model_unit κ t hκ ht o parity z (X.U_subset_large i hz) him
  have heq : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹ := by
    intro i j z hz him
    by_cases hij : i = j
    · subst j
      dsimp [Q]
      rw [if_pos rfl]
      exact (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit i z hz.1 him))).symm
    · simp only [Q, if_neg hij]
      exact (X.chart i).modelRatio_eq (X.chart j) hκ ht o parity
        (X.U_subset_large i hz.1) (X.U_subset_large j hz.2) him
  have hholo : ∀ i j, DifferentiableOn ℂ (Q i j) (X.cover.U i ∩ X.cover.U j) := by
    intro i j
    by_cases hij : i = j
    · simp only [Q, if_pos hij]
      exact differentiableOn_const _
    · simp only [Q, if_neg hij]
      exact ((X.chart i).modelRatio_holo (X.chart j) hκ ht o parity
        (X.overlap_avoids_marked hij)).mono
        (fun _ hz => ⟨X.U_subset_large i hz.1, X.U_subset_large j hz.2⟩)
  have hself : ∀ i, ∀ z ∈ X.cover.U i, Q i i z = 1 := by intros; simp [Q]
  have hmul : ∀ i j l, ∀ z ∈ X.cover.U i ∩ X.cover.U j ∩ X.cover.U l,
      Q i j z * Q j l z = Q i l z := by
    intro i j l
    apply eqOn_of_nonreal (((X.cover.isOpen i).inter (X.cover.isOpen j)).inter (X.cover.isOpen l))
      (((hholo i j).continuousOn.mono inter_subset_left).mul
        ((hholo j l).continuousOn.mono (fun _ hz => ⟨hz.1.2, hz.2⟩)))
      ((hholo i l).continuousOn.mono (fun _ hz => ⟨hz.1.1, hz.2⟩))
    intro z hz him
    change Q i j z * Q j l z = Q i l z
    rw [heq i j z hz.1 him, heq j l z ⟨hz.1.2, hz.2⟩ him, heq i l z ⟨hz.1.1, hz.2⟩ him]
    have hcancel := Matrix.nonsing_inv_mul ((X.chart j).M κ t o parity z)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hunit j z hz.1.2 him))
    calc
      _ = (X.chart i).M κ t o parity z *
        (((X.chart j).M κ t o parity z)⁻¹ * (X.chart j).M κ t o parity z) *
        ((X.chart l).M κ t o parity z)⁻¹ := by noncomm_ring
      _ = _ := by rw [hcancel]; simp
  exact ⟨⟨Q, hholo, hself, hmul⟩, heq⟩

/-- The model quotient has a uniform bound on each distinct overlap. -/
theorem Charts.model_pair_bound {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {i j : Fin X.count} (hij : i ≠ j) :
    ∃ B > (0 : ℝ), ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity z,
      z ∈ X.cover.U i ∩ X.cover.U j → z.im ≠ 0 →
      ‖(X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹‖ ≤ B := by
  let K := closure (X.cover.U i ∩ X.cover.U j)
  have hK := X.overlap_compact hij
  have hKi : K ⊆ X.large i \ marked C := fun z hz =>
    ⟨(X.overlap_subset i j hz).1, X.overlap_avoids_marked hij z (X.overlap_subset i j hz)⟩
  have hKj : K ⊆ X.large j \ marked C := fun z hz =>
    ⟨(X.overlap_subset i j hz).2, X.overlap_avoids_marked hij z (X.overlap_subset i j hz)⟩
  obtain ⟨A, hA, hbA⟩ := (X.chart i).model_bounded K hK hKi
  obtain ⟨B, hB, hbB⟩ := (X.chart j).model_bounded K hK hKj
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro κ t hκ ht o parity z hz him
  have hk : z ∈ K := subset_closure hz
  exact (norm_mul_le _ _).trans (mul_le_mul (hbA κ t hκ ht o parity z hk him).1
    (hbB κ t hκ ht o parity z hk him).2 (norm_nonneg _) hA.le)

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

