module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Algebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

theorem decoupleInverse_first_lens {c : ℂ} (hc : c ≠ 0) :
    decoupleInverse c * (1 + Matrix.single 1 0 c) = 1 + Matrix.single 0 1 ((2 * c)⁻¹) := by
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [decoupleInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> field_simp <;> ring

/-- The uncoupled true expression is an opened core times a conjugated unipotent remainder. -/
theorem frame_uncoupling_factorization (M O : Mat) (hO : IsUnit O) {c : ℂ} (hc : c ≠ 0) (r : ℂ) :
    M * decoupleInverse c * (1 + Matrix.single 1 0 c) * (1 + Matrix.single 2 0 r) * O⁻¹ =
      (M * (1 + Matrix.single 2 0 r) * O⁻¹) *
        (O * (1 + Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) * O⁻¹) := by
  have hdec := decoupleInverse_first_lens hc
  have hrow : ((1 + Matrix.single 0 1 ((2*c)⁻¹)) : Mat) * (1 + Matrix.single 2 0 r) =
      (1 + Matrix.single 2 0 r) * (1 + Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring
  have hcancel := Matrix.nonsing_inv_mul O ((Matrix.isUnit_iff_isUnit_det _).mp hO)
  calc
    _ = M * ((1 + Matrix.single 0 1 ((2*c)⁻¹)) * (1 + Matrix.single 2 0 r)) * O⁻¹ := by
      rw [Matrix.mul_assoc M (decoupleInverse c), hdec]
      simp only [Matrix.mul_assoc]
    _ = M * (1 + Matrix.single 2 0 r) *
        (1 + Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) * O⁻¹ := by
      rw [hrow]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      symm
      calc
        _ = (M * (1 + Matrix.single 2 0 r)) * (O⁻¹ * O) *
            (1 + Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) * O⁻¹ := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcancel, Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


