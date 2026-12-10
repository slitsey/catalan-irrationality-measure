module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix
open scoped Matrix.Norms.Operator

noncomputable def oneRestored (M O B T : Mat) : Mat := M * O * B⁻¹ * T * B * O⁻¹

theorem oneRestored_sub (M O B T : Mat) (hO : IsUnit O) (hB : IsUnit B) :
    oneRestored M O B T - M = M * O * B⁻¹ * (T - 1) * B * O⁻¹ := by
  have hBi := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hOi := Matrix.mul_nonsing_inv O ((Matrix.isUnit_iff_isUnit_det _).mp hO)
  have hc : M * O * B⁻¹ * B * O⁻¹ = M := by
    calc
      _ = M * O * (B⁻¹ * B) * O⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hBi, Matrix.mul_one, Matrix.mul_assoc, hOi, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, hc]
  rfl

theorem oneRestored_inverse (M O B T : Mat) (hO : IsUnit O) (hB : IsUnit B) :
    (oneRestored M O B T)⁻¹ = O * B⁻¹ * T⁻¹ * B * O⁻¹ * M⁻¹ := by
  simp only [oneRestored, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB),
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hO), Matrix.mul_assoc]

theorem oneRestored_inverse_sub (M O B T : Mat) (hO : IsUnit O) (hB : IsUnit B) :
    (oneRestored M O B T)⁻¹ - M⁻¹ = O * B⁻¹ * (T⁻¹ - 1) * B * O⁻¹ * M⁻¹ := by
  have hBi := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hOi := Matrix.mul_nonsing_inv O ((Matrix.isUnit_iff_isUnit_det _).mp hO)
  have hc : O * B⁻¹ * B * O⁻¹ * M⁻¹ = M⁻¹ := by
    calc
      _ = O * (B⁻¹ * B) * O⁻¹ * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ := by rw [hBi, Matrix.mul_one, hOi, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, hc,
    oneRestored_inverse M O B T hO hB]

theorem oneRestored_norm_errors (M O B T : Mat) (hO : IsUnit O) (hB : IsUnit B)
    {S I E : ℝ} (hM : ‖M‖ ≤ S) (hMi : ‖M⁻¹‖ ≤ I)
    (hBN : ‖B‖ ≤ S) (hBi : ‖B⁻¹‖ ≤ I) (hON : ‖O‖ ≤ E) (hOi : ‖O⁻¹‖ ≤ E) :
    ‖oneRestored M O B T - M‖ ≤ S ^ 2 * I * E ^ 2 * ‖T - 1‖ ∧
      ‖(oneRestored M O B T)⁻¹ - M⁻¹‖ ≤ S * I ^ 2 * E ^ 2 * ‖T⁻¹ - 1‖ := by
  constructor
  · rw [oneRestored_sub M O B T hO hB]
    calc
      _ ≤ S * E * I * ‖T - 1‖ * S * E :=
        norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
          (norm_mul_le_of_le (norm_mul_le_of_le hM hON) hBi) le_rfl) hBN) hOi
      _ = _ := by ring
  · rw [oneRestored_inverse_sub M O B T hO hB]
    calc
      _ ≤ E * I * ‖T⁻¹ - 1‖ * S * E * I :=
        norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
          (norm_mul_le_of_le (norm_mul_le_of_le hON hBi) le_rfl) hBN) hOi) hMi
      _ = _ := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
