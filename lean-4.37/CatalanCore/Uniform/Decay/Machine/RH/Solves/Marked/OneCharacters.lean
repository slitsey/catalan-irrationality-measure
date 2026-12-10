module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneAlgebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix
open scoped Matrix.Norms.Operator

noncomputable def oneUpper (κ w : ℂ) : Mat :=
  oneBase w * diagonal (![κ⁻¹, κ, 1, 1] : Fin 4 → ℂ)

noncomputable def oneLower (κ w : ℂ) : Mat :=
  oneBase w * diagonal (![κ, κ, κ⁻¹ ^ 2, 1] : Fin 4 → ℂ)

/-- The gap character is absorbed into the two constant column factors. -/
theorem one_left_character {κ : ℂ} (hκ : κ ≠ 0) (w : ℂ) :
    oneLower κ (-w) * zeroLowerInverse κ = oneUpper κ w := by
  simp only [oneLower, oneUpper, Matrix.mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneLower, oneUpper, oneBase, zeroLowerInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul_diagonal] <;>
      field_simp [hκ] <;> ring

theorem one_right_character {κ : ℂ} (hκ : κ ≠ 0) (w : ℂ) :
    oneLower κ w * diagonal (![κ⁻¹ ^ 2, 1, κ ^ 2, 1] : Fin 4 → ℂ) = oneUpper κ w := by
  simp only [oneLower, oneUpper, Matrix.mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneLower, oneUpper, oneBase, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul_diagonal] <;>
      field_simp [hκ] <;> ring

theorem oneUpper_unit {κ w : ℂ} (hκ : κ ≠ 0) (hw : w ≠ 0) : IsUnit (oneUpper κ w) := by
  apply (oneBase_unit hw).mul
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [hκ]

theorem oneLower_unit {κ w : ℂ} (hκ : κ ≠ 0) (hw : w ≠ 0) : IsUnit (oneLower κ w) := by
  apply (oneBase_unit hw).mul
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [hκ]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
