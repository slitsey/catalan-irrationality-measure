module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelInverse
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelOrdersPoint
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Matrix

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix
open scoped Matrix.Norms.Operator

/-- Scalar bounds control the limiting matrix and its inverse independently of the phase character. -/
theorem modelFrame_bounds_point (p : Beta.Tuple) {sign κ w d q s : ℂ}
    (hsign : ‖sign‖ = 1) (hκ : ‖κ‖ = 1) (hw : w ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    {B : ℝ} (hB : 1 ≤ B) (hQ : ‖q ^ p.g‖ ≤ B) (hQi : ‖q ^ (-p.g)‖ ≤ B)
    (hW : ‖w‖ ≤ B) (hWi : ‖w‖⁻¹ ≤ B) (hD : ‖d‖ ≤ B) (hDi : ‖d‖⁻¹ ≤ B)
    (hS : ‖s‖ ≤ B) (hSi : ‖s‖⁻¹ ≤ B) (upper : Bool) :
    ‖modelFrame p sign κ upper w d q s‖ ≤ 4 * B ^ 2 ∧
      ‖(modelFrame p sign κ upper w d q s)⁻¹‖ ≤ 4 * B ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  constructor
  · apply LimitProof.matrix_norm_le (sq_nonneg B)
    have hh := modelFrame_column_orders_point p hsign hκ hw upper hB (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1) hQ hQi hW hD (by simpa using hWi) (by simpa using hS)
    simpa using hh
  · have hsn : sign ≠ 0 := by intro he; simp [he] at hsign
    have hkn : κ ≠ 0 := by intro he; simp [he] at hκ
    rw [modelFrame_inverse_factor p hsn hkn hw hd hq hs upper]
    have hb : ‖baseModelInverse p w d q s‖ ≤ 4 * B ^ 2 := by
      apply LimitProof.matrix_norm_le (sq_nonneg B)
      have hqw : ‖q ^ (-p.g)‖ * ‖w‖⁻¹ ≤ B ^ 2 :=
        (mul_le_mul hQi hWi (inv_nonneg.mpr (norm_nonneg _)) hB0).trans_eq (by ring)
      have hqs : ‖q ^ p.g‖ * ‖s‖⁻¹ ≤ B ^ 2 :=
        (mul_le_mul hQ hSi (inv_nonneg.mpr (norm_nonneg _)) hB0).trans_eq (by ring)
      have hwd : ‖w‖ * ‖d‖⁻¹ ≤ B ^ 2 :=
        (mul_le_mul hW hDi (inv_nonneg.mpr (norm_nonneg _)) hB0).trans_eq (by ring)
      simp only [norm_zpow, _root_.zpow_neg, norm_inv] at hqw hqs hQi hQ
      intro r a
      fin_cases r <;> fin_cases a <;> simp [baseModelInverse, norm_mul, norm_div, norm_neg, div_eq_mul_inv, abs_of_nonneg hB0]
      all_goals first | positivity | nlinarith [norm_nonneg w, norm_nonneg d, norm_nonneg (q ^ p.g), norm_nonneg (q ^ (-p.g))]
    calc
      _ ≤ ‖modelGauge sign⁻¹ κ⁻¹ upper‖ * ‖baseModelInverse p w d q s‖ := norm_mul_le _ _
      _ ≤ 1 * (4 * B ^ 2) := mul_le_mul
        (modelGauge_norm_le (by simp [norm_inv, hsign]) (by simp [norm_inv, hκ]) upper) hb
        (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
