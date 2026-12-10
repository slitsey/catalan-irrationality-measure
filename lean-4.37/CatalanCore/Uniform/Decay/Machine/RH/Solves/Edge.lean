module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

 theorem edge_matrix_identities {s : ℂ} (hs : s ≠ 0) :
    let H := fun s : ℂ => !![Complex.cosh (2 * s), Complex.exp (-(2 * s)) / s; s * Complex.sinh (2 * s), -Complex.exp (-(2 * s))]
    H s = H (-s) * !![1, 2 / s; 0, 1] ∧ (H s).det = -1 ∧
    !![1, 0; 0, s⁻¹] * (H s * !![1, 0; -(s / 2), 1]) * !![Complex.exp (-(2 * s)), 0; 0, s * Complex.exp (2 * s)] = !![1 / 2, 1; 1 / 2, -1] ∧
    !![1, 0; 0, s⁻¹] * H s * !![Complex.exp (-(2 * s)), 0; 0, s * Complex.exp (2 * s)] =
      !![1 / 2 + Complex.exp (-(4 * s)) / 2, 1; 1 / 2 - Complex.exp (-(4 * s)) / 2, -1] := by
  dsimp only
  have he : Complex.exp (2 * s) ≠ 0 := Complex.exp_ne_zero _
  have hfour : Complex.exp (-(4 * s)) = (Complex.exp (2 * s))⁻¹ ^ 2 := by
    rw [show -(4 * s) = -(2 * s) + -(2 * s) by ring, Complex.exp_add, Complex.exp_neg]
    ring
  simp only [Complex.cosh, Complex.sinh, mul_neg, neg_neg, Complex.exp_neg, hfour]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  constructor
  · simp [Matrix.det_fin_two]
    field_simp
    <;> ring
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

#print axioms edge_matrix_identities

end CatalanCore.Uniform.Decay.Machine.RH
