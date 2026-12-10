module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneJumps

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology

noncomputable def onePolynomialPair : ℕ → ℂ → ℂ × ℂ
  | 0, _ => (1, 0)
  | n + 1, z => (z * (onePolynomialPair n z).1 + (z ^ 2 - 1) * (onePolynomialPair n z).2,
      (onePolynomialPair n z).1 + z * (onePolynomialPair n z).2)

noncomputable def oneEven (n : ℕ) (z : ℂ) : ℂ := (onePolynomialPair n z).1
noncomputable def oneOdd (n : ℕ) (z : ℂ) : ℂ := (onePolynomialPair n z).2

theorem oneEven_zero (z : ℂ) : oneEven 0 z = 1 := rfl
theorem oneOdd_zero (z : ℂ) : oneOdd 0 z = 0 := rfl

theorem oneEven_succ (n : ℕ) (z : ℂ) :
    oneEven (n + 1) z = z * oneEven n z + (z ^ 2 - 1) * oneOdd n z := rfl

theorem oneOdd_succ (n : ℕ) (z : ℂ) :
    oneOdd (n + 1) z = oneEven n z + z * oneOdd n z := rfl

theorem one_polynomials_analytic (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (oneEven n) z ∧ AnalyticAt ℂ (oneOdd n) z := by
  induction n with
  | zero => exact ⟨analyticAt_const, analyticAt_const⟩
  | succ n ih =>
    constructor
    · exact (analyticAt_id.mul ih.1).add (((analyticAt_id.pow 2).sub analyticAt_const).mul ih.2)
    · exact ih.1.add (analyticAt_id.mul ih.2)

theorem one_polynomial_branches (n : ℕ) (z w : ℂ) (hw : w ^ 2 = z ^ 2 - 1) :
    (z + w) ^ n = oneEven n z + w * oneOdd n z ∧
      (z - w) ^ n = oneEven n z - w * oneOdd n z := by
  induction n with
  | zero => simp [oneEven_zero, oneOdd_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih.1, ih.2, oneEven_succ, oneOdd_succ]
    constructor <;> linear_combination (oneOdd n z) * hw

theorem one_polynomial_bounds (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) (hs : ‖z ^ 2 - 1‖ ≤ 1) :
    ‖oneEven n z‖ ≤ (3 : ℝ) ^ n ∧ ‖oneOdd n z‖ ≤ (3 : ℝ) ^ n := by
  induction n with
  | zero => simp [oneEven_zero, oneOdd_zero]
  | succ n ih =>
    obtain ⟨hE, hO⟩ := ih
    constructor
    · rw [oneEven_succ]
      calc
        _ ≤ ‖z‖ * ‖oneEven n z‖ + ‖z ^ 2 - 1‖ * ‖oneOdd n z‖ := by
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 2 * (3 : ℝ) ^ n + 1 * (3 : ℝ) ^ n := by gcongr
        _ = _ := by rw [pow_succ]; ring
    · rw [oneOdd_succ]
      calc
        _ ≤ ‖oneEven n z‖ + ‖z‖ * ‖oneOdd n z‖ := by
          simpa only [norm_mul] using norm_add_le (oneEven n z) (z * oneOdd n z)
        _ ≤ (3 : ℝ) ^ n + 2 * (3 : ℝ) ^ n := by gcongr
        _ = _ := by rw [pow_succ]; ring

theorem one_preimage_negative_powers (g : ℕ) (z : ℂ) :
    Beta.z₂ z ^ (-(g : ℤ)) = oneEven g z - Beta.sq z * oneOdd g z ∧
      Beta.z₁ z ^ (-(g : ℤ)) = oneEven g z + Beta.sq z * oneOdd g z := by
  have h := one_polynomial_branches g z (Beta.sq z) (Beta.sq_squared z)
  have hi2 : (Beta.z₂ z)⁻¹ = Beta.z₁ z := by
    apply inv_eq_of_mul_eq_one_left
    exact Beta.z₁_mul_z₂ z
  have hi1 : (Beta.z₁ z)⁻¹ = Beta.z₂ z := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [mul_comm] using Beta.z₁_mul_z₂ z
  constructor
  · rw [zpow_neg, zpow_natCast, ← inv_pow, hi2]
    exact h.2
  · rw [zpow_neg, zpow_natCast, ← inv_pow, hi1]
    exact h.1

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
