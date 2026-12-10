module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.MatrixOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

/-- Embedding the active block preserves its distinguished column order. -/
theorem embed02_column_orders (A : Mat2) {B τ : ℝ} (hB : 1 ≤ B) (hτ : 0 ≤ τ)
    (hA : ∀ r : Fin 2, ‖A r 0‖ ≤ B ∧ ‖A r 1‖ ≤ B * τ) :
    ∀ r a, ‖embed02 A r a‖ ≤ B * (if a = 2 then τ else 1) := by
  intro r a
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  fin_cases r <;> fin_cases a <;> simp only [embed02, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  all_goals norm_num
  all_goals first | exact (hA 0).1 | exact (hA 0).2 | exact (hA 1).1 | exact (hA 1).2 | exact hB | positivity

/-- The bounded active inverse row remains the bounded row in sheet two. -/
theorem embed02_inverse_row_orders (A : Mat2) {B τ : ℝ} (hB : 1 ≤ B) (hτ : 1 ≤ τ)
    (hA : ∀ a : Fin 2, ‖A 0 a‖ ≤ B * τ ∧ ‖A 1 a‖ ≤ B) :
    ∀ r a, ‖embed02 A r a‖ ≤ B * (if r = 2 then 1 else τ) := by
  intro r a
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hτ0 : 0 ≤ τ := le_trans (by norm_num) hτ
  have hBT : 1 ≤ B * τ := by nlinarith
  fin_cases r <;> fin_cases a <;> simp only [embed02, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  all_goals norm_num
  all_goals first | exact (hA 0).1 | exact (hA 0).2 | exact (hA 1).1 | exact (hA 1).2 | exact hBT | positivity

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
