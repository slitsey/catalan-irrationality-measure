module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamDefs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Matrix
@[expose] public section
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem elementary_inverse (a b : Fin 4) (hab : a ≠ b) (c : ℂ) :
    (1 + single a b c : Mat)⁻¹ = 1 + single a b (-c) := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.single_neg]
  have hs : (single a b c : Mat) * single a b c = 0 :=
    Matrix.single_mul_single_of_ne c a b a hab.symm c
  calc
    (1 + single a b c : Mat) * (1 + -(single a b c)) = 1 - single a b c * single a b c := by noncomm_ring
    _ = 1 := by rw [hs]; simp

/-- Conjugating an exterior row jump by its first lens cancels precisely its second entry. -/
theorem exterior_first_lens (c a b : ℂ) :
    (1 + single (1 : Fin 4) (0 : Fin 4) (-c)) *
      (1 + single (0 : Fin 4) (2 : Fin 4) a + single (1 : Fin 4) (2 : Fin 4) b) *
      (1 + single (1 : Fin 4) (0 : Fin 4) c) =
      (1 : Mat) + single 0 2 a + single 1 2 (b - c * a) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

/-- The two row openings turn a nonzero elementary jump into its weighted swap. -/
theorem opened_row_jump (a : ℂ) (ha : a ≠ 0) :
    (1 + single (2 : Fin 4) (0 : Fin 4) (-a⁻¹)) *
      (1 + single (0 : Fin 4) (2 : Fin 4) a) *
      (1 + single (2 : Fin 4) (0 : Fin 4) (-a⁻¹)) =
      (!![0,0,a,0; 0,1,0,0; -a⁻¹,0,0,0; 0,0,0,1] : Mat) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_succ, ha] <;> field_simp <;> ring


/-- In the saturated interval the only omitted entry is the upper off-diagonal one. -/
theorem saturated_jump (c d : ℂ) :
    (1 + single (1 : Fin 4) (0 : Fin 4) (-d)) *
      (!![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1] : Mat) *
      (1 + single (1 : Fin 4) (0 : Fin 4) c) =
      diagonal (![c,-d,1,1] : Fin 4 → ℂ) + single 0 1 1 + single 1 0 (1-d*c) := by
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [Matrix.mul_apply,Matrix.single_apply,Matrix.one_apply,Matrix.diagonal_apply,Fin.sum_univ_succ] <;> ring

/-- The column openings act in their own block and retain the free swap in the other block. -/
theorem opened_column_jump (b : ℂ) (hb : b ≠ 0) :
    (1 + single (3 : Fin 4) (2 : Fin 4) (-b⁻¹)) *
      ((!![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1] : Mat) + single 2 3 b) *
      (1 + single (3 : Fin 4) (2 : Fin 4) (-b⁻¹)) =
      (!![0,1,0,0; 1,0,0,0; 0,0,0,b; 0,0,-b⁻¹,0] : Mat) := by
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [Matrix.mul_apply,Matrix.single_apply,Matrix.one_apply,Fin.sum_univ_succ,hb] <;> field_simp <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
