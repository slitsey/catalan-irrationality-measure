module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelCore

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Set Matrix
open scoped Matrix.Norms.Operator

theorem quarterGauge_inverse {z : ℂ} (hz : z ≠ 0) :
    (quarterGauge z)⁻¹ = Matrix.diagonal ![z ^ (1/4 : ℂ),z ^ (-1/4 : ℂ)] := by
  apply Matrix.inv_eq_left_inv
  rw [quarterGauge,Matrix.diagonal_mul_diagonal]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal_apply]
  all_goals rw [← Complex.cpow_add _ _ hz]
  all_goals norm_num

theorem compact_quarterGauge_inverse_bound {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℂ} (hf : ContinuousOn f K) (hf0 : ∀ z ∈ K, f z ≠ 0) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ K, ‖(quarterGauge (f z))⁻¹‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := compact_real_cpow_bound hK hf hf0 (1/4)
  obtain ⟨C,hC,hc⟩ := compact_real_cpow_bound hK hf hf0 (-1/4)
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  intro z hz
  rw [quarterGauge_inverse (hf0 z hz),Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hB hC)).mpr
  intro a
  fin_cases a
  · exact le_trans (by simpa using hb z hz) (le_add_of_nonneg_right hC)
  · exact le_trans (by simpa using hc z hz) (le_add_of_nonneg_left hB)

theorem compact_modelCore_bounds {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℂ} (hf : ContinuousOn f K) (hf0 : ∀ z ∈ K, f z ≠ 0) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ K, ‖modelCore (f z)‖ ≤ B ∧ ‖(modelCore (f z))⁻¹‖ ≤ B := by
  obtain ⟨A,hA,ha⟩ := compact_quarterGauge_bound hK hf hf0
  obtain ⟨C,hC,hc⟩ := compact_quarterGauge_inverse_bound hK hf hf0
  let B := A*‖AiryProof.normalization‖+‖AiryProof.normalization⁻¹‖*C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro z hz
  constructor
  · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (ha z hz) (norm_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hC)))
  · rw [modelCore,Matrix.mul_inv_rev]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hc z hz) (norm_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg hA (norm_nonneg _))))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
