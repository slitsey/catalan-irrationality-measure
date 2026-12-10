module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScaledBlock
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.UniformMatching

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

theorem scaledMatchingConstant_formula {w : ℂ} (hw : w ≠ 0) :
    scaledMatchingConstant w = !![1 / 2, w⁻¹; w / 2, -1] := by
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [scaledMatchingConstant, scaleDiag, matchingConstant, Matrix.mul_apply, Fin.sum_univ_two, hw]
  all_goals ring

theorem scaledMatchingConstant_unit {w : ℂ} (hw : w ≠ 0) : IsUnit (scaledMatchingConstant w) := by
  rw [Matrix.isUnit_iff_isUnit_det, scaledMatchingConstant_formula hw, Matrix.det_fin_two]
  have he : (1 / 2 : ℂ) * -1 - w⁻¹ * (w / 2) = -1 := by field_simp; ring
  change IsUnit ((1 / 2 : ℂ) * -1 - w⁻¹ * (w / 2))
  rw [he]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The elementary matching error remains uniformly small after the coordinate gauges on compact subsets. -/
theorem normalizedScaledBlock_error {m w : ℂ} (hm : m ≠ 0) (hw : w ≠ 0) (opened : Bool) :
    ‖normalizedScaledBlock opened m w - scaledMatchingConstant w‖ ≤
      (‖scaleDiag w‖ * ‖scaleDiag w⁻¹‖) * (‖matchingError‖ / 2) * Real.exp (-4 * (m * w).re) := by
  rw [normalizedScaledBlock_eq hm hw]
  have he : scaleDiag w * normalizedBlock opened (m * w) * scaleDiag w⁻¹ - scaledMatchingConstant w =
      scaleDiag w * (normalizedBlock opened (m * w) - matchingConstant) * scaleDiag w⁻¹ := by
    dsimp [scaledMatchingConstant]
    noncomm_ring
  rw [he]
  calc
    _ ≤ (‖scaleDiag w‖ * ‖normalizedBlock opened (m * w) - matchingConstant‖) * ‖scaleDiag w⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖scaleDiag w‖ * ((‖matchingError‖ / 2) * Real.exp (-4 * (m * w).re))) * ‖scaleDiag w⁻¹‖ := by
      gcongr
      exact normalizedBlock_norm_error (mul_ne_zero hm hw) opened
    _ = _ := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge



