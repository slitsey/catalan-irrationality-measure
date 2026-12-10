module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Matrix

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- A diagonal entry in the two diagonal gauges is unaffected by the first lens. -/
theorem normalized_diagonal_entry (d e : Fin 4 → ℂ) (he : ∀ a, e a ≠ 0)
    (Y : Mat) (c : ℂ) (a : Fin 4) (ha : a ≠ 0) :
    (diagonal d * Y * (1 + single (1 : Fin 4) (0 : Fin 4) c) * (diagonal e)⁻¹) a a =
      d a * Y a a * (e a)⁻¹ := by
  rw [diagonal_inv e he, Matrix.mul_diagonal, firstLens_column _ c a a ha,
    Matrix.diagonal_mul]

/-- Double inversion of a nonzero diagonal is exact. -/
theorem diagonal_inv_inv (e : Fin 4 → ℂ) (he : ∀ a, e a ≠ 0) :
    (diagonal e)⁻¹⁻¹ = diagonal e := by
  rw [diagonal_inv e he, diagonal_inv (fun a => (e a)⁻¹) (fun a => inv_ne_zero (he a))]
  simp

/-- The corresponding inverse diagonal entry is unaffected by the first lens. -/
theorem normalized_inverse_diagonal_entry (d e : Fin 4 → ℂ)
    (hd : ∀ a, d a ≠ 0) (he : ∀ a, e a ≠ 0)
    (Y : Mat) (c : ℂ) (a : Fin 4) (ha : a ≠ 1) :
    (diagonal d * Y * (1 + single (1 : Fin 4) (0 : Fin 4) c) * (diagonal e)⁻¹)⁻¹ a a =
      e a * Y⁻¹ a a * (d a)⁻¹ := by
  simp only [Matrix.mul_inv_rev, diagonal_inv_inv e he, firstLens_inverse, diagonal_inv d hd]
  rw [Matrix.diagonal_mul,
    firstLens_row _ (-c) a a ha, Matrix.mul_diagonal]
  ring

/-- A bound on the normalized matrix gives the physical diagonal coefficient bound. -/
theorem diagonal_entry_bound (d e : Fin 4 → ℂ)
    (hd : ∀ a, d a ≠ 0) (he : ∀ a, e a ≠ 0)
    (Y : Mat) (c : ℂ) (a : Fin 4) (ha : a ≠ 0) {M : ℝ}
    (hM : ‖diagonal d * Y * (1 + single (1 : Fin 4) (0 : Fin 4) c) * (diagonal e)⁻¹‖ ≤ M) :
    ‖Y a a‖ ≤ M * ‖e a‖ / ‖d a‖ := by
  have hentry := (Matrix.norm_apply_le_linfty_opNorm
    (diagonal d * Y * (1 + single (1 : Fin 4) (0 : Fin 4) c) * (diagonal e)⁻¹) a a).trans hM
  rw [normalized_diagonal_entry d e he Y c a ha, norm_mul, norm_mul, norm_inv] at hentry
  have hx : ‖d a‖ * ‖Y a a‖ ≤ M * ‖e a‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr (he a))).mp (by simpa [div_eq_mul_inv] using hentry)
  exact (le_div_iff₀ (norm_pos_iff.mpr (hd a))).mpr (by nlinarith)

/-- A bound on one normalized inverse row gives its physical inverse diagonal coefficient. -/
theorem inverse_diagonal_entry_bound (d e : Fin 4 → ℂ)
    (hd : ∀ a, d a ≠ 0) (he : ∀ a, e a ≠ 0)
    (Y : Mat) (c : ℂ) (a : Fin 4) (ha : a ≠ 1) {M : ℝ}
    (hM : ‖(diagonal d * Y * (1 + single (1 : Fin 4) (0 : Fin 4) c) * (diagonal e)⁻¹)⁻¹ a‖ ≤ M) :
    ‖Y⁻¹ a a‖ ≤ M * ‖d a‖ / ‖e a‖ := by
  have hentry := (norm_le_pi_norm
    ((diagonal d * Y * (1 + single (1 : Fin 4) (0 : Fin 4) c) * (diagonal e)⁻¹)⁻¹ a) a).trans hM
  rw [normalized_inverse_diagonal_entry d e hd he Y c a ha, norm_mul, norm_mul, norm_inv] at hentry
  have hx : ‖e a‖ * ‖Y⁻¹ a a‖ ≤ M * ‖d a‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr (hd a))).mp (by simpa [div_eq_mul_inv] using hentry)
  exact (le_div_iff₀ (norm_pos_iff.mpr (he a))).mpr (by nlinarith)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof


