module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneMatrixErrors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGeometryBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix
open scoped Matrix.Norms.Operator

theorem one_restored_uniform_bound {κ z : ℂ} (hκ : ‖κ‖ = 1)
    (hz : ‖z - 1‖ ≤ (1 / 4 : ℝ)) (him : z.im ≠ 0) (O T : Mat) (hO : IsUnit O)
    {E Z : ℝ} (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hON : ‖O‖ ≤ E) (hOi : ‖O⁻¹‖ ≤ E)
    (hT : ‖T - 1‖ ≤ Z * ‖z - 1‖) (hTi : ‖T⁻¹ - 1‖ ≤ Z * ‖z - 1‖) :
    ‖oneRestored (oneModel κ z) O (oneBase (Beta.sq z)) T - oneModel κ z‖ ≤ 64 * E ^ 2 * Z ∧
    ‖(oneRestored (oneModel κ z) O (oneBase (Beta.sq z)) T)⁻¹ - (oneModel κ z)⁻¹‖ ≤ 64 * E ^ 2 * Z := by
  let F := oneInverseFactor z
  have hF : 0 ≤ F := le_trans zero_le_one (le_max_left _ _)
  have hsq : ‖Beta.sq z‖ ≤ 1 := (one_disc_geometry hz).2.2.2.2.1
  have hBN : ‖oneBase (Beta.sq z)‖ ≤ 4 := by
    simpa only [max_eq_left hsq, mul_one] using oneBase_norm_le (Beta.sq z)
  have hBi : ‖(oneBase (Beta.sq z))⁻¹‖ ≤ 4 * F := by
    rw [oneBase_inverse (Beta.sq_ne_zero_offReal him)]
    exact oneBaseInverse_norm_le _
  have hMN : ‖oneModel κ z‖ ≤ 4 := by
    simpa only [max_eq_left hsq, mul_one] using oneModel_norm_le hκ z
  have hMi : ‖(oneModel κ z)⁻¹‖ ≤ 4 * F := oneModel_inverse_norm_le hκ him
  have hb := oneRestored_norm_errors (oneModel κ z) O (oneBase (Beta.sq z)) T hO
    (oneBase_unit (Beta.sq_ne_zero_offReal him)) hMN hMi hBN hBi hON hOi
  have hfac := one_inverse_factor_bounds hz him
  constructor
  · calc
      _ ≤ 4 ^ 2 * (4 * F) * E ^ 2 * (Z * ‖z - 1‖) := hb.1.trans (by gcongr)
      _ = 64 * E ^ 2 * Z * (‖z - 1‖ * F) := by ring
      _ ≤ 64 * E ^ 2 * Z * 1 := mul_le_mul_of_nonneg_left hfac.1 (by positivity)
      _ = _ := mul_one _
  · calc
      _ ≤ 4 * (4 * F) ^ 2 * E ^ 2 * (Z * ‖z - 1‖) := hb.2.trans (by gcongr)
      _ = 64 * E ^ 2 * Z * (‖z - 1‖ * F ^ 2) := by ring
      _ ≤ 64 * E ^ 2 * Z * 1 := mul_le_mul_of_nonneg_left hfac.2 (by positivity)
      _ = _ := mul_one _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
