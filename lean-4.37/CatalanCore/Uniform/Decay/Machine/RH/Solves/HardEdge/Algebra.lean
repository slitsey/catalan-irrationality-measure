module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.HardEdge

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

noncomputable def decouple (c : ℂ) : Mat :=
  !![1, -(2 * c)⁻¹, 0, 0; c, 1 / 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
noncomputable def decoupleInverse (c : ℂ) : Mat :=
  !![1 / 2, (2 * c)⁻¹, 0, 0; -c, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem decouple_unit {c : ℂ} (hc : c ≠ 0) : IsUnit (decouple c) := by
  have hleft : decouple c * decoupleInverse c = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [decouple, decoupleInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
      field_simp <;> ring
  have hright : decoupleInverse c * decouple c = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [decouple, decoupleInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
      field_simp <;> ring
  exact ⟨⟨decouple c, decoupleInverse c, hleft, hright⟩, rfl⟩

theorem decoupleInverse_unit {c : ℂ} (hc : c ≠ 0) : IsUnit (decoupleInverse c) := by
  have hi : (decouple c)⁻¹ = decoupleInverse c := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [decouple, decoupleInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
      field_simp <;> ring
  rw [← hi]
  exact Matrix.isUnit_nonsing_inv_iff.mpr (decouple_unit hc)
/-- The raw first lens is the decoupled basis followed by one upper unipotent factor. -/
theorem first_lens_decouple {c : ℂ} (hc : c ≠ 0) :
    decouple c * (1 + Matrix.single 0 1 ((2 * c)⁻¹)) = 1 + Matrix.single 1 0 c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decouple, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;>
    field_simp <;> ring

/-- Both raw row-weight entries collapse to the active 0-2 block. -/
theorem band_jump_decouple (c d : ℂ) :
    (1 + Matrix.single 0 2 d + Matrix.single 1 2 (c * d)) * decouple c =
      decouple c * (1 + Matrix.single 0 2 d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decouple, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

/-- Across the slit the symmetric and antisymmetric columns have scalar jumps. -/
theorem gap_jump_decouple {c : ℂ} (hc : c ≠ 0) :
    (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat) * decouple c =
      decouple c⁻¹ * Matrix.diagonal (![c, -c⁻¹, 1, 1] : Fin 4 → ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decouple, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    field_simp <;> ring

/-- The uncoupling factor after a row opening; the spectator correction is also unipotent. -/
theorem lip_uncouple (β ell : ℂ) :
    (1 - Matrix.single 2 0 ell) * (1 + Matrix.single 0 1 β) * (1 + Matrix.single 2 0 ell) =
      (1 + Matrix.single 0 1 β - Matrix.single 2 1 (ell * β) : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

#print axioms decouple_unit
#print axioms first_lens_decouple
#print axioms band_jump_decouple
#print axioms gap_jump_decouple
#print axioms lip_uncouple

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


