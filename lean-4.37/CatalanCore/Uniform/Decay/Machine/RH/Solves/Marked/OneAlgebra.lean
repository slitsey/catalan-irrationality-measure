module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroModel

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix
open scoped Matrix.Norms.Operator

noncomputable def oneBase (w : ℂ) : Mat :=
  !![1, 1, 0, 0; w, -w, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

noncomputable def oneBaseInverse (w : ℂ) : Mat :=
  !![1 / 2, (2 * w)⁻¹, 0, 0; 1 / 2, -(2 * w)⁻¹, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem oneBase_inverse_products {w : ℂ} (hw : w ≠ 0) :
    oneBase w * oneBaseInverse w = 1 ∧ oneBaseInverse w * oneBase w = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [oneBase, oneBaseInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
      field_simp [hw] <;> ring

theorem oneBase_unit {w : ℂ} (hw : w ≠ 0) : IsUnit (oneBase w) :=
  isUnit_iff_exists.mpr ⟨oneBaseInverse w, (oneBase_inverse_products hw).1, (oneBase_inverse_products hw).2⟩

theorem oneBase_inverse {w : ℂ} (hw : w ≠ 0) : (oneBase w)⁻¹ = oneBaseInverse w :=
  Matrix.inv_eq_right_inv (oneBase_inverse_products hw).1

theorem oneBase_monodromy (w : ℂ) : oneBase (-w) * zeroLower 1 = oneBase w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneBase, zeroLower, Matrix.mul_apply, Fin.sum_univ_succ]

theorem one_inverse_rows {w : ℂ} (hw : w ≠ 0) (a b c d e : ℂ) :
    (triangular a b c d e * oneBase w)⁻¹ 2 = ![0, 0, 1, -c] ∧
      (triangular a b c d e * oneBase w)⁻¹ 3 = ![0, 0, 0, 1] := by
  rw [Matrix.mul_inv_rev, oneBase_inverse hw, triangular_inverse]
  constructor <;> ext i <;> fin_cases i <;>
    simp [oneBaseInverse, triangular, Matrix.mul_apply, Fin.sum_univ_succ]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
