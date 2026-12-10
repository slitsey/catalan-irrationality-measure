module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneModel
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Matrix
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Matrix
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootOne

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

theorem diagonal_norm_le_one_of_unit (d : Fin 4 → ℂ) (hd : ∀ a, ‖d a‖ = 1) :
    ‖diagonal d‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun a => (hd a).le)

theorem diagonal_inverse_norm_le_one_of_unit (d : Fin 4 → ℂ) (hd : ∀ a, ‖d a‖ = 1) :
    ‖(diagonal d)⁻¹‖ ≤ 1 := by
  rw [StepsProof.diagonal_inv d (fun a => Weights.ne_zero_of_norm_eq_one (hd a))]
  apply diagonal_norm_le_one_of_unit
  intro a
  simp only [norm_inv, hd, inv_one]

theorem oneBase_norm_le (w : ℂ) : ‖oneBase w‖ ≤ 4 * max 1 ‖w‖ := by
  apply LimitProof.matrix_norm_le (by positivity : 0 ≤ max 1 ‖w‖)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [oneBase] <;>
    linarith [le_max_left (1 : ℝ) ‖w‖, le_max_right (1 : ℝ) ‖w‖]

theorem oneBaseInverse_norm_le (w : ℂ) : ‖oneBaseInverse w‖ ≤ 4 * max 1 ‖(2 * w)⁻¹‖ := by
  apply LimitProof.matrix_norm_le (by positivity : 0 ≤ max 1 ‖(2 * w)⁻¹‖)
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [oneBaseInverse] <;>
    linarith [le_max_left (1 : ℝ) ‖(2 * w)⁻¹‖, le_max_right (1 : ℝ) ‖(2 * w)⁻¹‖]

theorem oneModel_norm_le {κ : ℂ} (hκ : ‖κ‖ = 1) (z : ℂ) :
    ‖oneModel κ z‖ ≤ 4 * max 1 ‖Beta.sq z‖ := by
  have hU : ∀ a : Fin 4, ‖(![κ⁻¹, κ, 1, 1] : Fin 4 → ℂ) a‖ = 1 := by
    intro a; fin_cases a <;> simp [hκ]
  have hL : ∀ a : Fin 4, ‖(![κ, κ, κ⁻¹ ^ 2, 1] : Fin 4 → ℂ) a‖ = 1 := by
    intro a; fin_cases a <;> simp [hκ]
  unfold oneModel oneUpper oneLower
  split_ifs <;>
    exact (norm_mul_le _ _).trans <| (mul_le_mul (oneBase_norm_le _) (diagonal_norm_le_one_of_unit _ (by assumption))
      (norm_nonneg _) (by positivity)).trans (by simp)

theorem oneModel_inverse_norm_le {κ : ℂ} (hκ : ‖κ‖ = 1) {z : ℂ} (him : z.im ≠ 0) :
    ‖(oneModel κ z)⁻¹‖ ≤ 4 * max 1 ‖(2 * Beta.sq z)⁻¹‖ := by
  have hU : ∀ a : Fin 4, ‖(![κ⁻¹, κ, 1, 1] : Fin 4 → ℂ) a‖ = 1 := by
    intro a; fin_cases a <;> simp [hκ]
  have hL : ∀ a : Fin 4, ‖(![κ, κ, κ⁻¹ ^ 2, 1] : Fin 4 → ℂ) a‖ = 1 := by
    intro a; fin_cases a <;> simp [hκ]
  unfold oneModel oneUpper oneLower
  split_ifs <;> rw [Matrix.mul_inv_rev, oneBase_inverse (Beta.sq_ne_zero_offReal him)] <;>
    exact (norm_mul_le _ _).trans <| (mul_le_mul (diagonal_inverse_norm_le_one_of_unit _ (by assumption))
      (oneBaseInverse_norm_le _) (norm_nonneg _) zero_le_one).trans (by simp)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
