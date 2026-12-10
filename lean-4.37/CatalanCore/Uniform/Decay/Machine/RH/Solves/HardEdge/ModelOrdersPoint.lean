module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelGauge

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix
open scoped Matrix.Norms.Operator

/-- The limiting block keeps the vanishing spectator column and the inverse-root active column separate. -/
theorem modelFrame_column_orders_point (p : Beta.Tuple) {sign κ w d q s : ℂ}
    (hsign : ‖sign‖ = 1) (hκ : ‖κ‖ = 1) (hw : w ≠ 0) (upper : Bool)
    {B τp τm : ℝ} (hB : 1 ≤ B) (hp : 0 ≤ τp) (hm : 1 ≤ τm)
    (hQ : ‖q ^ p.g‖ ≤ B) (hQi : ‖q ^ (-p.g)‖ ≤ B)
    (hW : ‖w‖ ≤ B) (hD : ‖d‖ ≤ B)
    (hWi : ‖w‖⁻¹ ≤ B * τm) (hS : ‖s‖ ≤ B * τp) :
    ∀ r a, ‖modelFrame p sign κ upper w d q s r a‖ ≤
      B ^ 2 * (if a = 1 then τp else if a = 2 then τm else 1) := by
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hprod : ‖w‖ * ‖q ^ p.g‖ ≤ B ^ 2 :=
    (mul_le_mul hW hQ (norm_nonneg _) hB0).trans_eq (by ring)
  have hinv : ‖d‖ * ‖w‖⁻¹ ≤ B ^ 2 * τm := by
    have hh := mul_le_mul hD hWi (inv_nonneg.mpr (norm_nonneg _)) hB0
    nlinarith
  have hspec : ‖s‖ * ‖q ^ (-p.g)‖ ≤ B ^ 2 * τp := by
    have hh := mul_le_mul hS hQi (norm_nonneg _) (mul_nonneg hB0 hp)
    nlinarith
  have hlarge : B ≤ B ^ 2 * τm := by nlinarith
  simp only [norm_zpow, _root_.zpow_neg, norm_inv] at hQ hQi hprod hspec
  rw [modelFrame_formula p sign κ upper hw]
  intro r a
  cases upper <;> fin_cases r <;> fin_cases a <;>
    simp [modelCore, norm_mul, norm_div, norm_inv, hsign, hκ, div_eq_mul_inv, abs_of_nonneg hB0]
  all_goals first | positivity | nlinarith [norm_nonneg w, norm_nonneg d, norm_nonneg (q ^ p.g), norm_nonneg (q ^ (-p.g))]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
