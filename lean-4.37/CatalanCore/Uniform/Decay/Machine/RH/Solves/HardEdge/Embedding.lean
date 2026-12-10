module

public import CatalanCore.Uniform.Decay.Machine.RH.HardEdge
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

/-- Embed the active hard-edge pair in sheets zero and two, fixing the spectator sheets. -/
def embed02 (A : Matrix (Fin 2) (Fin 2) ℂ) : Mat :=
  !![A 0 0, 0, A 0 1, 0; 0, 1, 0, 0; A 1 0, 0, A 1 1, 0; 0, 0, 0, 1]

theorem embed02_one : embed02 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed02, Matrix.one_apply]

theorem embed02_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed02 (A * B) = embed02 A * embed02 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed02, Matrix.mul_apply, Fin.sum_univ_succ]

theorem embed02_unit {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A) : IsUnit (embed02 A) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨⟨embed02 A, embed02 A⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← embed02_mul, Matrix.mul_nonsing_inv _ hu, embed02_one]
  · rw [← embed02_mul, Matrix.nonsing_inv_mul _ hu, embed02_one]

noncomputable def edge02 (s : ℂ) : Mat := embed02 (edge s)

theorem edge02_unit {s : ℂ} (hs : s ≠ 0) : IsUnit (edge02 s) := by
  apply embed02_unit
  rw [Matrix.isUnit_iff_isUnit_det, (hardEdge hs).2.1]
  exact (isUnit_iff_ne_zero).mpr (by norm_num)

theorem edge02_jump {s : ℂ} (hs : s ≠ 0) :
    edge02 s = edge02 (-s) * (1 + Matrix.single 0 2 (2 / s)) := by
  have he : embed02 (!![1, 2 / s; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 + Matrix.single 0 2 (2 / s) : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embed02, Matrix.one_apply, Matrix.single_apply]
  rw [edge02, (hardEdge hs).1, embed02_mul, he]
  rfl

/-- The edge normalization identities pass unchanged through the four-sheet embedding. -/
theorem edge02_normalized {s : ℂ} (hs : s ≠ 0) :
    embed02 (!![1, 0; 0, s⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) *
      (edge02 s * embed02 (!![1, 0; -(s / 2), 1] : Matrix (Fin 2) (Fin 2) ℂ)) *
      embed02 (!![Complex.exp (-(2 * s)), 0; 0, s * Complex.exp (2 * s)] : Matrix (Fin 2) (Fin 2) ℂ) =
      embed02 (!![1 / 2, 1; 1 / 2, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [edge02, ← embed02_mul]
  exact congrArg embed02 (hardEdge hs).2.2.1

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

