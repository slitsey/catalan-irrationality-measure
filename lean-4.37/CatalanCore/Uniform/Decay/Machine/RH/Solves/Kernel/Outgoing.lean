module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.OuterNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.LensBounds

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric Matrix
open scoped Matrix.Norms.Operator

/-- The outgoing normalized row has the exact third-sheet exponential bound. -/
theorem outgoing_row_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {D : Lenses} {δ : ℝ} (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ) {z : ℂ}
    (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ‖(lensMatrix P D j t k (zeroOffset P) z * (outer C j z)⁻¹) 3‖ ≤
      Real.exp (rowRate C z * j) := by
  rw [lensMatrix_zeroOffset, outer_inverse_eq_diagonal, ordered_lens_diagonal_row]
  have hc := column_opening_bound hP C hD j h0 h1
  dsimp at hc
  have htwo : ‖nominalColumn P D j z * (outerEntry C j z 2)⁻¹‖ ≤
      Real.exp (rowRate C z * j) := by
    rw [norm_mul, norm_inverse_outerEntry]
    convert hc using 1 <;> congr 1 <;> simp only [rowRate] <;> ring
  have hthree : ‖(outerEntry C j z 3)⁻¹‖ = Real.exp (rowRate C z * j) := by
    rw [norm_inverse_outerEntry]
    congr 1
    unfold rowRate
    ring
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro a
  fin_cases a
  · norm_num <;> positivity
  · norm_num <;> positivity
  · exact htwo
  · convert hthree.le using 1 <;> norm_num

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

