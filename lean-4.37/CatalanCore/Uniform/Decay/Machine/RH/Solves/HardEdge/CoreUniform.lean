module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CoreMatching

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

theorem scaleDiag_norm_le {w : ℂ} {B : ℝ} (hB : 1 ≤ B) (hw : ‖w‖ ≤ B) :
    ‖scaleDiag w‖ ≤ 2 * B := by
  apply LimitProof.matrix_norm_le (le_trans (by norm_num) hB)
  intro r a
  fin_cases r <;> fin_cases a <;> simp [scaleDiag]
  all_goals first | exact hB | exact hw | linarith

theorem scaleDiag_inverse {w : ℂ} (hw : w ≠ 0) : (scaleDiag w)⁻¹ = scaleDiag w⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext r a
  fin_cases r <;> fin_cases a <;> simp [scaleDiag, Matrix.mul_apply, Fin.sum_univ_two, hw]

theorem scaleDiag_product_bound {w : ℂ} (hw : w ≠ 0) {B : ℝ}
    (hB : 1 ≤ B) (hW : ‖w‖ ≤ B) (hWi : ‖w‖⁻¹ ≤ B) :
    ‖scaleDiag w‖ * ‖scaleDiag w⁻¹‖ ≤ 4 * B ^ 2 := by
  have hh := mul_le_mul (scaleDiag_norm_le hB hW)
    (scaleDiag_norm_le hB (by simpa only [norm_inv] using hWi))
    (norm_nonneg (scaleDiag w⁻¹)) (show 0 ≤ 2 * B by linarith)
  nlinarith

/-- Uniform block matching after bounded diagonal weights. -/
theorem matchingCore_uniform {α : Type*} (p : α → Beta.Tuple)
    (sign κ : ℕ → α → ℂ) (m : ℕ → ℂ) (w d q s : α → ℂ) (opened : α → Bool)
    {c B : ℝ} (hc : 0 < c) (hB : 1 ≤ B)
    (hm : ∀ n ≥ 1, m n ≠ 0) (hw : ∀ a, w a ≠ 0)
    (hsign : ∀ n a, ‖sign n a‖ = 1) (hκ : ∀ n a, ‖κ n a‖ = 1)
    (hb : ∀ a, ‖q a ^ (p a).g‖ ≤ B ∧ ‖q a ^ (-(p a).g)‖ ≤ B ∧
      ‖w a‖ ≤ B ∧ ‖w a‖⁻¹ ≤ B ∧ ‖d a‖ ≤ B ∧ ‖s a‖ ≤ B)
    (hphase : ∀ n ≥ 1, ∀ a, opened a = false → c * n ≤ (m n * w a).re)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a,
      ‖matchingCore (p a) (sign n a) (κ n a) (opened a) (m n) (w a) (d a) (q a) (s a) -
        modelFrame (p a) (sign n a) (κ n a) true (w a) (d a) (q a) (s a)‖ ≤ ε := by
  have hB0 : 0 ≤ B := by linarith
  have hBp : 0 < 4 * B ^ 2 := by positivity
  have hδ : 0 < ε / (4 * B ^ 2) := div_pos hε hBp
  have hblock := normalizedScaledBlock_uniform m w opened hc (by positivity : 0 ≤ 4 * B ^ 2)
    hm hw (fun a => scaleDiag_product_bound (hw a) hB (hb a).2.2.1 (hb a).2.2.2.1)
    hphase (ε / (4 * B ^ 2)) hδ
  filter_upwards [hblock] with n hn
  intro a
  have hd := matchingDiagonal_norm_le (p a) (hsign n a) (hκ n a) hB
    (hb a).1 (hb a).2.1 (hb a).2.2.2.2.1 (hb a).2.2.2.2.2
  calc
    _ ≤ 4 * ‖normalizedScaledBlock (opened a) (m n) (w a) - scaledMatchingConstant (w a)‖ *
        ‖matchingDiagonal (p a) (sign n a) (κ n a) (d a) (q a) (s a)‖ := matchingCore_error ..
    _ ≤ 4 * (ε / (4 * B ^ 2)) * B ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hn a) (by norm_num)) hd (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

