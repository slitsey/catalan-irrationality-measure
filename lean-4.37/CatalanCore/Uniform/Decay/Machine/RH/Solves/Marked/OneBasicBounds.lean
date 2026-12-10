module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OuterBound
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LogEndpoint

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem triangular_sub_one_norm_le (a b c d e : ℂ) :
    ‖triangular a b c d e - 1‖ ≤ 4 * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖) := by
  apply LimitProof.matrix_norm_le (by positivity)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [triangular, Matrix.one_apply] <;>
    linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d, norm_nonneg e]

theorem triangular_inverse_sub_one_norm_le (a b c d e : ℂ) :
    ‖(triangular a b c d e)⁻¹ - 1‖ ≤
      4 * (‖a‖ + ‖b‖ + ‖c‖ + ‖a‖ * ‖c‖ + ‖d‖ + ‖b‖ * ‖c‖ + ‖e‖) := by
  rw [triangular_inverse]
  have h := triangular_sub_one_norm_le (-a) (-b) (-c) (a * c - d) (b * c - e)
  simp only [norm_neg] at h
  have hd : ‖a * c - d‖ ≤ ‖a‖ * ‖c‖ + ‖d‖ := by simpa only [norm_mul] using norm_sub_le (a * c) d
  have he : ‖b * c - e‖ ≤ ‖b‖ * ‖c‖ + ‖e‖ := by simpa only [norm_mul] using norm_sub_le (b * c) e
  linarith

theorem matrix_row_norm_le (A : Mat) (r : Fin 4) : ‖A r‖ ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
  intro a
  exact Matrix.norm_apply_le_linfty_opNorm A r a

/-- One bound works for either logarithmic face and is independent of the chosen disc radius. -/
theorem unit_disc_weighted_log_bound :
    ∃ K > (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w‖ * ‖Complex.log w‖ ≤ K := by
  let W : ℝ → ℝ := fun r => |r * Real.log r| + r * Real.pi
  have hc : Continuous W := Real.continuous_mul_log.abs.add (continuous_id.mul continuous_const)
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image hc.continuousOn
  refine ⟨max K 0 + 1, by positivity, ?_⟩
  intro w hw
  have hmem : ‖w‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hw⟩
  have hv : W ‖w‖ ≤ K := hK (mem_image_of_mem W hmem)
  have hb := Beta.norm_mul_log_le w
  rw [norm_mul] at hb
  dsimp [W] at hv
  linarith [le_max_left K 0]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
