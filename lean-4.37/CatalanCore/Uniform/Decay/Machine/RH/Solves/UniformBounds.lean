module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelSystem

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- One bound controls every model parameter and every complete overlap of the finite cover. -/
theorem Charts.model_uniform_bound {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) : ∃ R > (0 : ℝ), ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 →
      ∀ o parity (T : Transition X.cover 4),
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
        T.Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹) →
      ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, ‖T.Q i j z‖ ≤ R := by
  classical
  have hpair : ∀ i j : Fin X.count, ∃ B > (0 : ℝ), ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 →
      ∀ o parity z, z ∈ X.cover.U i ∩ X.cover.U j → z.im ≠ 0 →
        ‖(X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹‖ ≤ B := by
    intro i j
    by_cases hij : i = j
    · subst j
      refine ⟨1, by norm_num, ?_⟩
      intro κ t hκ ht o parity z hz him
      have hu := (X.chart i).model_unit κ t hκ ht o parity z (X.U_subset_large i hz.1) him
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
      simp
    · exact X.model_pair_bound hij
  choose B hpos hb using hpair
  let R : ℝ := 1 + ∑ i : Fin X.count, ∑ j : Fin X.count, B i j
  have hnon : ∀ i j, 0 ≤ B i j := fun i j => (hpos i j).le
  have hsum : 0 ≤ ∑ i : Fin X.count, ∑ j : Fin X.count, B i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnon i j))
  have hR : 0 < R := by dsimp [R]; linarith
  have hle : ∀ i j, B i j ≤ R := by
    intro i j
    have hj : B i j ≤ ∑ l : Fin X.count, B i l :=
      Finset.single_le_sum (fun l _ => hnon i l) (Finset.mem_univ j)
    have hi : (∑ l : Fin X.count, B i l) ≤ ∑ k : Fin X.count, ∑ l : Fin X.count, B k l :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hnon k l)) (Finset.mem_univ i)
    exact (hj.trans hi).trans (by dsimp [R]; linarith)
  refine ⟨R, hR, ?_⟩
  intro κ t hκ ht o parity T heq i j
  apply norm_le_of_nonreal ((X.cover.isOpen i).inter (X.cover.isOpen j)) (T.holo i j).continuousOn R
  intro z hz him
  rw [heq i j z hz him]
  exact (hb i j κ t hκ ht o parity z hz him).trans (hle i j)

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

