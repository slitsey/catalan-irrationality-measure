module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroRaw

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Matrix
open scoped Matrix.Norms.Operator

theorem zeroModel_one_inverse (z : ℂ) : (zeroModel 1 z)⁻¹ = zeroModel 1 z := by
  unfold zeroModel
  split_ifs
  · simp
  · exact Matrix.inv_eq_right_inv zero_permutation_squared

theorem zeroModel_one_norm_bound (z : ℂ) : ‖zeroModel 1 z‖ ≤ max 1 ‖zeroLower 1‖ := by
  unfold zeroModel
  split_ifs
  · simpa using (le_max_left (1 : ℝ) ‖zeroLower 1‖)
  · exact le_max_right _ _

theorem zeroRaw_norm_bounds {f : ℝ → ℂ} {z : ℂ} {B : ℝ} (hB : ‖primitive f z‖ ≤ B) :
    ‖zeroRaw f z‖ ≤ (1 + B) * max 1 ‖zeroLower 1‖ ∧
      ‖(zeroRaw f z)⁻¹‖ ≤ (1 + B) * max 1 ‖zeroLower 1‖ := by
  have hc : ‖triangular 0 0 (primitive f z) 0 0‖ ≤ 1 + B := by
    have h := triangular_norm_le 0 0 (primitive f z) 0 0
    simp only [norm_zero, add_zero, zero_add] at h
    linarith
  have hci : ‖(triangular 0 0 (primitive f z) 0 0)⁻¹‖ ≤ 1 + B := by
    rw [triangular_inverse]
    simp only [neg_zero, zero_mul, sub_zero]
    have h := triangular_norm_le 0 0 (-primitive f z) 0 0
    simp only [norm_zero, norm_neg, add_zero, zero_add] at h
    linarith
  have hp := zeroModel_one_norm_bound z
  have hpi : ‖(zeroModel 1 z)⁻¹‖ ≤ max 1 ‖zeroLower 1‖ := by rw [zeroModel_one_inverse]; exact hp
  have hB0 : 0 ≤ 1 + B := by linarith [norm_nonneg (primitive f z)]
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul hc hp (norm_nonneg _) hB0)
  · rw [zeroRaw, Matrix.mul_inv_rev]
    calc
      _ ≤ ‖(zeroModel 1 z)⁻¹‖ * ‖(triangular 0 0 (primitive f z) 0 0)⁻¹‖ := norm_mul_le _ _
      _ ≤ max 1 ‖zeroLower 1‖ * (1 + B) :=
        mul_le_mul hpi hci (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
      _ = _ := mul_comm _ _

theorem zeroRaw_bounded_of_primitive {f : ℝ → ℂ}
    (hf : ∃ B : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 → ‖primitive f z‖ ≤ B) :
    ∃ A : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 → ‖zeroRaw f z‖ ≤ A ∧ ‖(zeroRaw f z)⁻¹‖ ≤ A := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨(1 + B) * max 1 ‖zeroLower 1‖, ?_⟩
  filter_upwards [hB] with z hz him
  exact zeroRaw_norm_bounds (hz him)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
