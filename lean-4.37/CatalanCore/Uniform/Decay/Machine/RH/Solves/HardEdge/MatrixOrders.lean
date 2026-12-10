module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Converse
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Inverse

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

/-- Multiplication on the left preserves separate column orders. -/
theorem column_orders_mul_left (L M : Mat) (B : ℝ) (hB : 0 ≤ B) (w : Fin 4 → ℝ)
    (hM : ∀ r a, ‖M r a‖ ≤ B * w a) :
    ∀ r a, ‖(L * M) r a‖ ≤ 4 * ‖L‖ * B * w a := by
  intro r a
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ i : Fin 4, ‖L r i * M i a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ‖L‖ * (B * w a) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_apply_le_linfty_opNorm L r i) (hM i a)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Multiplication on the right preserves separate row orders. -/
theorem row_orders_mul_right (M R : Mat) (B : ℝ) (hB : 0 ≤ B) (w : Fin 4 → ℝ)
    (hM : ∀ r a, ‖M r a‖ ≤ B * w r) :
    ∀ r a, ‖(M * R) r a‖ ≤ 4 * B * ‖R‖ * w r := by
  intro r a
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ i : Fin 4, ‖M r i * R i a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, (B * w r) * ‖R‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hM r i) (Matrix.norm_apply_le_linfty_opNorm R i a)
        (norm_nonneg _) ((norm_nonneg _).trans (hM r i))
    _ = _ := by simp; ring

/-- A right factor preserving the distinguished column preserves its separate order. -/
theorem column_orders_mul_preserving (M R : Mat) (B : ℝ) (hB : 0 ≤ B) (τ : ℝ)
    (hM : ∀ r a, ‖M r a‖ ≤ B * (if a = 2 then τ else 1))
    (hR : ∀ r a, (r = 2 ↔ a = 2) ∨ R r a = 0) :
    ∀ r a, ‖(M * R) r a‖ ≤ 4 * B * ‖R‖ * (if a = 2 then τ else 1) := by
  intro r a
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ i : Fin 4, ‖M r i * R i a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, (B * (if a = 2 then τ else 1)) * ‖R‖ := by
      apply Finset.sum_le_sum
      intro i _
      rcases hR i a with hi | hi
      · have he : (if i = 2 then τ else 1) = (if a = 2 then τ else 1) := by simp only [hi]
        rw [norm_mul]
        have hm := hM r i
        rw [he] at hm
        exact mul_le_mul hm (Matrix.norm_apply_le_linfty_opNorm R i a)
          (norm_nonneg _) ((norm_nonneg _).trans hm)
      · rw [hi, mul_zero, norm_zero]
        have hnonneg : 0 ≤ B * (if a = 2 then τ else 1) := (norm_nonneg _).trans (hM r a)
        exact mul_nonneg hnonneg (norm_nonneg _)
    _ = _ := by simp; ring

/-- A left factor preserving row classes preserves their separate orders. -/
theorem row_orders_mul_preserving (L M : Mat) (B : ℝ) (w : Fin 4 → ℝ)
    (hM : ∀ r a, ‖M r a‖ ≤ B * w r)
    (hL : ∀ r i, w i = w r ∨ L r i = 0) :
    ∀ r a, ‖(L * M) r a‖ ≤ 4 * ‖L‖ * B * w r := by
  intro r a
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ i : Fin 4, ‖L r i * M i a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ‖L‖ * (B * w r) := by
      apply Finset.sum_le_sum
      intro i _
      rcases hL r i with hi | hi
      · rw [norm_mul]
        have hm := hM i a
        rw [hi] at hm
        exact mul_le_mul (Matrix.norm_apply_le_linfty_opNorm L r i) hm
          (norm_nonneg _) (norm_nonneg _)
      · rw [hi, zero_mul, norm_zero]
        exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hM r a))
    _ = _ := by simp; ring
end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

