module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScaledUniform
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Matrix

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

noncomputable def matchingDiagonal (p : Beta.Tuple) (sign κ d q s : ℂ) : Mat :=
  Matrix.diagonal (![κ⁻¹ * q ^ p.g, κ * s * q ^ (-p.g), sign * κ * d, 1] : Fin 4 → ℂ)

noncomputable def matchingCore (p : Beta.Tuple) (sign κ : ℂ) (opened : Bool) (m w d q s : ℂ) : Mat :=
  embed02 (normalizedScaledBlock opened m w) * matchingDiagonal p sign κ d q s

theorem modelFrame_upper_flat (p : Beta.Tuple) (sign κ w d q s : ℂ) :
    modelFrame p sign κ true w d q s = embed02 (scaledMatchingConstant w) * matchingDiagonal p sign κ d q s := by
  rw [modelFrame, embed02_mul, Matrix.mul_assoc]
  congr 1
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [matchingDiagonal, embed02, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]

theorem embed02_sub_norm_le (A B : Mat2) : ‖embed02 A - embed02 B‖ ≤ 4 * ‖A - B‖ := by
  apply LimitProof.matrix_norm_le (norm_nonneg (A - B))
  intro r a
  fin_cases r <;> fin_cases a <;> simp [embed02]
  all_goals first
    | exact norm_nonneg _
    | simpa only [Matrix.sub_apply] using Matrix.norm_apply_le_linfty_opNorm (A - B) (0 : Fin 2) (0 : Fin 2)
    | simpa only [Matrix.sub_apply] using Matrix.norm_apply_le_linfty_opNorm (A - B) (0 : Fin 2) (1 : Fin 2)
    | simpa only [Matrix.sub_apply] using Matrix.norm_apply_le_linfty_opNorm (A - B) (1 : Fin 2) (0 : Fin 2)
    | simpa only [Matrix.sub_apply] using Matrix.norm_apply_le_linfty_opNorm (A - B) (1 : Fin 2) (1 : Fin 2)

theorem matchingCore_error (p : Beta.Tuple) (sign κ : ℂ) (opened : Bool) (m w d q s : ℂ) :
    ‖matchingCore p sign κ opened m w d q s - modelFrame p sign κ true w d q s‖ ≤
      4 * ‖normalizedScaledBlock opened m w - scaledMatchingConstant w‖ * ‖matchingDiagonal p sign κ d q s‖ := by
  rw [matchingCore, modelFrame_upper_flat, ← sub_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (embed02_sub_norm_le _ _) (norm_nonneg _))

theorem matchingDiagonal_norm_le (p : Beta.Tuple) {sign κ d q s : ℂ}
    (hsign : ‖sign‖ = 1) (hκ : ‖κ‖ = 1) {B : ℝ} (hB : 1 ≤ B)
    (hQ : ‖q ^ p.g‖ ≤ B) (hQi : ‖q ^ (-p.g)‖ ≤ B) (hD : ‖d‖ ≤ B) (hS : ‖s‖ ≤ B) :
    ‖matchingDiagonal p sign κ d q s‖ ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hprod : ‖s‖ * ‖q ^ (-p.g)‖ ≤ B ^ 2 :=
    (mul_le_mul hS hQi (norm_nonneg _) hB0).trans_eq (by ring)
  simp only [norm_zpow, _root_.zpow_neg, norm_inv] at hQ hQi hprod
  rw [matchingDiagonal, Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg B)).mpr
  intro a
  fin_cases a <;> simp [norm_mul, norm_inv, hsign, hκ, abs_of_nonneg hB0]
  all_goals nlinarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

