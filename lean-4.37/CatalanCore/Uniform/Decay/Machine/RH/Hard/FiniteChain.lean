module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

/-- The accumulated exponent of a chain is an exact quadratic. -/
theorem finite_chain (N : ℕ) (D : ℕ → ℂ) (A : ℝ) :
    ∀ j ≥ N, (∀ l ≥ N, l < j → ‖D (l + 1)‖ ≤ Real.exp (A * l) * ‖D l‖) →
      ‖D j‖ ≤ ‖D N‖ * Real.exp (A / 2 *
        ((j : ℝ) ^ 2 - j - ((N : ℝ) ^ 2 - N))) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simp
  | succ j hj ih =>
    intro h
    have hprev := ih (fun l hl hlj => h l hl (by omega))
    calc
      ‖D (j + 1)‖ ≤ Real.exp (A * j) * ‖D j‖ := h j hj (by omega)
      _ ≤ Real.exp (A * j) *
          (‖D N‖ * Real.exp (A / 2 * ((j : ℝ) ^ 2 - j - ((N : ℝ) ^ 2 - N)))) :=
        mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        push_cast
        ring

end CatalanCore.Uniform.Decay.Machine.RH.Hard

