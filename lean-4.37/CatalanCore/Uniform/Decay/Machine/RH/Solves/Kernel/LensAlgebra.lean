module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Matrix

/-- An elementary shear is inverted by changing its coefficient sign. -/
theorem shear_inverse (a b : Fin 4) (hab : a ≠ b) (c : ℂ) :
    (1 + Matrix.single a b c : Mat)⁻¹ = 1 - Matrix.single a b c := by
  apply Matrix.inv_eq_right_inv
  have hh : (Matrix.single a b c : Mat) * Matrix.single a b c = 0 :=
    Matrix.single_mul_single_of_ne c a b a hab.symm c
  noncomm_ring [hh]

/-- The fourth row of the ordered lens product. -/
theorem ordered_lens_row (c r b : ℂ) :
    ((1 + Matrix.single 1 0 c) * (1 + Matrix.single 2 0 r) *
      (1 + Matrix.single 3 2 b) : Mat) 3 = ![0, 0, b, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- The displacement vector after undoing all three openings. -/
theorem ordered_lens_inverse_vector (c r b u v : ℂ) :
    ((1 + Matrix.single 1 0 c) * (1 + Matrix.single 2 0 r) *
      (1 + Matrix.single 3 2 b) : Mat)⁻¹ *ᵥ ![u, v, 0, 0] =
      ![u, v - c * u, -r * u, b * r * u] := by
  simp only [Matrix.mul_inv_rev, shear_inverse 1 0 (by decide), shear_inverse 2 0 (by decide), shear_inverse 3 2 (by decide)]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Matrix.sub_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof


