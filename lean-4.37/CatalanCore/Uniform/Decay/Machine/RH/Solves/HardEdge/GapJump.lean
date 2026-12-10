module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawFrame

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

/-- Undoing the decoupling restores the physical exchange on the first gap. -/
theorem gap_inverse_decouple {c : ℂ} (hc : c ≠ 0) :
    Matrix.diagonal (![c, -c⁻¹, 1, 1] : Fin 4 → ℂ) * decoupleInverse c =
      decoupleInverse c⁻¹ * (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decoupleInverse, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    field_simp <;> ring

/-- The reciprocal Joukowski traces and opposite square-root traces produce exactly the physical gap jump. -/
theorem raw_gap_exchange (A : Mat2) (E : Mat) {q : ℂ} (hq : q ≠ 0) (s d : ℂ) :
    E * embed02 (A * Matrix.diagonal (![q, d] : Fin 2 → ℂ)) *
        Matrix.diagonal (![1, s * q⁻¹, 1, 1] : Fin 4 → ℂ) * decoupleInverse (q ^ 2) =
      (E * embed02 (A * Matrix.diagonal (![q⁻¹, d] : Fin 2 → ℂ)) *
        Matrix.diagonal (![1, -s * q, 1, 1] : Fin 4 → ℂ) * decoupleInverse ((q ^ 2)⁻¹)) *
        (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat) := by
  have hcore : embed02 (A * Matrix.diagonal (![q, d] : Fin 2 → ℂ)) *
      Matrix.diagonal (![1, s * q⁻¹, 1, 1] : Fin 4 → ℂ) =
      (embed02 (A * Matrix.diagonal (![q⁻¹, d] : Fin 2 → ℂ)) *
      Matrix.diagonal (![1, -s * q, 1, 1] : Fin 4 → ℂ)) *
      Matrix.diagonal (![q ^ 2, -(q ^ 2)⁻¹, 1, 1] : Fin 4 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embed02, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
      field_simp <;> ring
  rw [Matrix.mul_assoc E, hcore]
  simp only [Matrix.mul_assoc]
  rw [gap_inverse_decouple (pow_ne_zero _ hq)]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

