module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.LensAlgebra

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Matrix

/-- Only two entries of the outgoing lens row survive the diagonal normalization. -/
theorem ordered_lens_diagonal_row (c r b : ℂ) (d : Fin 4 → ℂ) :
    (((1 + single 1 0 c) * (1 + single 2 0 r) * (1 + single 3 2 b) : Mat) * diagonal d) 3 =
      ![0, 0, b * d 2, d 3] := by
  change (((1 + single 1 0 c) * (1 + single 2 0 r) * (1 + single 3 2 b) : Mat) 3) ᵥ* diagonal d = _
  rw [ordered_lens_row]
  ext i
  fin_cases i <;> simp [vecMul_diagonal]

/-- The incoming lens vector has three entries once the disjoint opening product is zero. -/
theorem ordered_lens_diagonal_vector (c r b u v : ℂ) (d : Fin 4 → ℂ) (hbr : b * r = 0) :
    (diagonal d * ((1 + single 1 0 c) * (1 + single 2 0 r) *
      (1 + single 3 2 b) : Mat)⁻¹) *ᵥ ![u, v, 0, 0] =
      ![d 0 * u, d 1 * (v - c * u), d 2 * (-r * u), 0] := by
  rw [← Matrix.mulVec_mulVec, ordered_lens_inverse_vector]
  ext i
  fin_cases i <;> simp [mulVec_diagonal, ← mul_assoc, hbr]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
