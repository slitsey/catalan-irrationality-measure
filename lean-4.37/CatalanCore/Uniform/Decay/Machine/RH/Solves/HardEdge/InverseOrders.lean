module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.MatrixOrders
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.InverseWeights

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

/-- The explicit inverse core keeps the spectator and active inverse roots in distinct rows. -/
theorem inverseCore_row_orders (p : Beta.Tuple) (A : Mat2) (d z : ℂ) {B τ : ℝ}
    (hB : 1 ≤ B) (hτ : 1 ≤ τ)
    (hq : ‖(Beta.z₂ z ^ p.g)⁻¹‖ ≤ B) (hd : ‖d⁻¹‖ ≤ B)
    (hs : ‖(Beta.sq z * Beta.z₂ z ^ (-p.g))⁻¹‖ ≤ B ^ 2 * τ)
    (hA : ∀ a : Fin 2, ‖A 0 a‖ ≤ B * τ ∧ ‖A 1 a‖ ≤ B) :
    ∀ r a, ‖inverseCore p A d z r a‖ ≤ B ^ 2 * (if r = 2 then 1 else τ) := by
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hτ0 : 0 ≤ τ := le_trans (by norm_num) hτ
  have h0 (a : Fin 2) : ‖(Beta.z₂ z ^ p.g)⁻¹ * A 0 a‖ ≤ B ^ 2 * τ := by
    rw [norm_mul]
    calc
      _ ≤ B * (B * τ) := mul_le_mul hq (hA a).1 (norm_nonneg _) hB0
      _ = _ := by ring
  have h1 (a : Fin 2) : ‖d⁻¹ * A 1 a‖ ≤ B ^ 2 := by
    rw [norm_mul]
    simpa only [pow_two] using mul_le_mul hd (hA a).2 (norm_nonneg _) hB0
  have hlarge : 1 ≤ B ^ 2 * τ := by nlinarith [sq_nonneg B]
  intro r a
  fin_cases r <;> fin_cases a <;> dsimp [inverseCore]
  all_goals norm_num
  all_goals first | simpa using h0 0 | simpa using h0 1 | simpa using h1 0 | simpa using h1 1 | simpa using hs | simpa using hlarge | positivity

/-- The inverse decoupling preserves the bounded row at sheet two. -/
theorem decouple_row_orders (p : Beta.Tuple) (z : ℂ) (M : Mat) (B τ : ℝ)
    (hM : ∀ r a, ‖M r a‖ ≤ B * (if r = 2 then 1 else τ)) :
    ∀ r a, ‖(decouple (Beta.z₂ z ^ (2 * p.g)) * M) r a‖ ≤
      4 * ‖decouple (Beta.z₂ z ^ (2 * p.g))‖ * B * (if r = 2 then 1 else τ) := by
  apply row_orders_mul_preserving _ _ B _ hM
  intro r i
  fin_cases r <;> fin_cases i <;> norm_num [decouple]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

