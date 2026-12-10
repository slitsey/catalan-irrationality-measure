module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneModelUniform

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix
open scoped Matrix.Norms.Operator

theorem one_branch_inverse_last_rows (b : Bool) {κ w : ℂ} (hκ : ‖κ‖ = 1) (hw : w ≠ 0) :
    ‖(oneBase w * oneDiagonal b κ)⁻¹ 2‖ ≤ 1 ∧ ‖(oneBase w * oneDiagonal b κ)⁻¹ 3‖ ≤ 1 := by
  have hk := Weights.ne_zero_of_norm_eq_one hκ
  rw [Matrix.mul_inv_rev, oneBase_inverse hw]
  cases b <;> simp only [oneDiagonal, Bool.false_eq_true, ite_false, ite_true]
  all_goals
    rw [StepsProof.diagonal_inv _ (by intro a; fin_cases a <;> simp [hk])]
    constructor <;> apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr <;> intro a <;> fin_cases a <;>
      simp [Matrix.diagonal_mul, oneBaseInverse, hκ]

theorem oneModel_inverse_last_rows {κ : ℂ} (hκ : ‖κ‖ = 1) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(oneModel κ z)⁻¹ 2‖ ≤ 1 ∧ ‖(oneModel κ z)⁻¹ 3‖ ≤ 1 := by
  unfold oneModel
  split_ifs
  · simpa only [oneUpper, oneDiagonal, ite_true] using one_branch_inverse_last_rows true hκ (Beta.sq_ne_zero_offReal hz)
  · simpa only [oneLower, oneDiagonal, Bool.false_eq_true, ite_false] using one_branch_inverse_last_rows false hκ (Beta.sq_ne_zero_offReal hz)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
