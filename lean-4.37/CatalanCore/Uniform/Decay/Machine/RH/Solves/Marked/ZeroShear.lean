module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroModelNorm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamAlgebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem zero_lower_shear_inverse {κ : ℂ} (hκ : κ ≠ 0) (s : ℂ) :
    (zeroLower κ + Matrix.single 2 3 s)⁻¹ =
      zeroLowerInverse κ + Matrix.single 2 3 (-s * κ ^ 2) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zeroLower, zeroLowerInverse, Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, hκ] <;> field_simp [hκ] <;> ring

theorem zero_model_shear_inverse {κ : ℂ} (hκ : κ ≠ 0) (z s : ℂ) :
    (zeroModel κ z + Matrix.single 2 3 s)⁻¹ = (zeroModel κ z)⁻¹ +
      Matrix.single 2 3 (-s * (if 0 ≤ z.im then 1 else κ ^ 2)) := by
  unfold zeroModel
  split_ifs
  · simpa using Seams.elementary_inverse 2 3 (by decide) s
  · rw [zero_lower_shear_inverse hκ, zeroLower_inverse hκ]

set_option maxHeartbeats 800000 in
/-- One scalar correction controls the full frame and inverse errors equally. -/
theorem zero_model_shear_errors {κ : ℂ} (hκ : ‖κ‖ = 1) (z s : ℂ) :
    ‖zeroModel κ z + Matrix.single 2 3 s - zeroModel κ z‖ ≤ 4 * ‖s‖ ∧
    ‖(zeroModel κ z + Matrix.single 2 3 s)⁻¹ - (zeroModel κ z)⁻¹‖ ≤ 4 * ‖s‖ := by
  constructor
  · simpa only [add_sub_cancel_left] using Seams.norm_single_le 2 3 s
  · rw [zero_model_shear_inverse (Weights.ne_zero_of_norm_eq_one hκ), add_sub_cancel_left]
    by_cases him : 0 ≤ z.im
    · simpa only [if_pos him, mul_one, norm_neg] using Seams.norm_single_le 2 3 (-s)
    · have hc : ‖-s * κ ^ 2‖ = ‖s‖ := by rw [norm_mul, norm_neg, norm_pow, hκ]; simp
      rw [if_neg him]
      exact (Seams.norm_single_le 2 3 (-s * κ ^ 2)).trans (by rw [hc])

set_option maxHeartbeats 800000 in
theorem zero_model_shear_norms {κ : ℂ} (hκ : ‖κ‖ = 1) (z s : ℂ) :
    ‖zeroModel κ z + Matrix.single 2 3 s‖ ≤ 1 + 4 * ‖s‖ ∧
      ‖(zeroModel κ z + Matrix.single 2 3 s)⁻¹‖ ≤ 1 + 4 * ‖s‖ := by
  have hm := zeroModel_norms hκ z
  have he := zero_model_shear_errors hκ z s
  constructor
  · exact (norm_add_le _ _).trans (by rw [hm.1]; have hc := Seams.norm_single_le 2 3 s; linarith)
  · have hc := he.2
    rw [zero_model_shear_inverse (Weights.ne_zero_of_norm_eq_one hκ), add_sub_cancel_left] at hc
    rw [zero_model_shear_inverse (Weights.ne_zero_of_norm_eq_one hκ)]
    exact (norm_add_le _ _).trans (by rw [hm.2]; linarith)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
