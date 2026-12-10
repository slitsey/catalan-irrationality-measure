module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.OuterNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.LensBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.FirstLens

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric Matrix
open scoped Matrix.Norms.Operator

/-- The normalized incoming displacement is bounded by the maximum of the first two sheet phases. -/
theorem incoming_vector_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {D : Lenses} {δ : ℝ} (hD : D.Adapted C δ) (j : ℕ) {t k z : ℂ}
    (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ 1) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ‖(outer C j z * (lensMatrix P D j t k (zeroOffset P) z)⁻¹) *ᵥ
        ![Beta.z₂ z ^ (-(Beta.nominal P j).g), Beta.z₁ z ^ (-(Beta.nominal P j).g), 0, 0]‖ ≤
      (2 + 3 / Real.pi * ‖Beta.sq z‖) * Real.exp (columnRate C z * j) := by
  let u := Beta.z₂ z ^ (-(Beta.nominal P j).g)
  let v := Beta.z₁ z ^ (-(Beta.nominal P j).g)
  let c := nominalFirst P D j k z
  let r := nominalRow P D j t z
  let d := outerEntry C j z
  let B := Real.exp (columnRate C z * j)
  let T := 3 / Real.pi * ‖Beta.sq z‖
  have hB : 0 < B := Real.exp_pos _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hu : ‖d 0‖ * ‖u‖ ≤ B := by
    simpa [u, d, B] using root_outer_weight_reflected hP C j z (0 : Fin 2)
  have hv : ‖d 1‖ * ‖Beta.z₂ z ^ (Beta.nominal P j).g‖ ≤ B := by
    simpa [d, B] using root_outer_weight_reflected hP C j z (1 : Fin 2)
  have hc : ‖v - c * u‖ ≤ 2 * ‖Beta.z₂ z ^ (Beta.nominal P j).g‖ := by
    exact first_lens_displacement_bound D z k (Beta.nominal P j).g hk
  have hfirst : ‖d 0 * u‖ ≤ B := by simpa only [norm_mul] using hu
  have hsecond : ‖d 1 * (v - c * u)‖ ≤ 2 * B := by
    rw [norm_mul]
    calc
      _ ≤ ‖d 1‖ * (2 * ‖Beta.z₂ z ^ (Beta.nominal P j).g‖) :=
        mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ = 2 * (‖d 1‖ * ‖Beta.z₂ z ^ (Beta.nominal P j).g‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by norm_num)
  have hr : ‖d 2‖ * ‖r‖ ≤ T * ‖d 0‖ := by
    have hh := row_opening_bound hP C hD j ht h0 h1
    simpa only [d, r, nominalRow, T, norm_outerEntry, mul_comm] using hh
  have hthird : ‖d 2 * (-r * u)‖ ≤ T * B := by
    rw [norm_mul, norm_mul, norm_neg]
    calc
      _ = (‖d 2‖ * ‖r‖) * ‖u‖ := by ring
      _ ≤ (T * ‖d 0‖) * ‖u‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ = T * (‖d 0‖ * ‖u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hT
  rw [outer_eq_diagonal, lensMatrix_zeroOffset,
    ordered_lens_diagonal_vector _ _ _ _ _ _ (nominal_column_mul_row hD j t z)]
  change ‖![d 0 * u, d 1 * (v - c * u), d 2 * (-r * u), 0]‖ ≤ (2 + T) * B
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  fin_cases a
  · simp only [Matrix.cons_val_zero]
    exact hfirst.trans (by nlinarith)
  · simp only [Matrix.cons_val_one]
    exact hsecond.trans (by nlinarith)
  · simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
    exact hthird.trans (by nlinarith)
  · norm_num <;> positivity

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

