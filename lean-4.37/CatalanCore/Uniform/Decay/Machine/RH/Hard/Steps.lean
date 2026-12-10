module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open scoped BigOperators

/-- Multiply the estimates for the single moves at one size. -/
theorem steps_bound (W j : ℕ) (D : ℕ → ℂ) (Γ : ℕ → ℝ) (ε : ℝ)
    (h : ∀ i < W, ‖D (i + 1)‖ ≤ Real.exp ((Γ i + ε) * j) * ‖D i‖) :
    ‖D W‖ ≤ Real.exp (((∑ i ∈ Finset.range W, Γ i) + W * ε) * j) * ‖D 0‖ := by
  have aux : ∀ m ≤ W, ‖D m‖ ≤
      Real.exp (((∑ i ∈ Finset.range m, Γ i) + m * ε) * j) * ‖D 0‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      calc
        ‖D (m + 1)‖ ≤ Real.exp ((Γ m + ε) * j) * ‖D m‖ := h m (by omega)
        _ ≤ Real.exp ((Γ m + ε) * j) *
            (Real.exp (((∑ i ∈ Finset.range m, Γ i) + m * ε) * j) * ‖D 0‖) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
        _ = _ := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
          congr 2
          push_cast
          ring
  exact aux W le_rfl

/-- A coupling admitted at a size is admitted at all earlier sizes. -/
theorem coupling_mono {δ : ℝ} (hδ : 0 ≤ δ) {a b : ℕ} (hab : a ≤ b)
    {k : ℂ} (hk : ‖k‖ ≤ Real.exp (-δ * b)) : ‖k‖ ≤ Real.exp (-δ * a) := by
  apply hk.trans
  apply Real.exp_le_exp.mpr
  have hc : (a : ℝ) ≤ b := by exact_mod_cast hab
  nlinarith

end CatalanCore.Uniform.Decay.Machine.RH.Hard
