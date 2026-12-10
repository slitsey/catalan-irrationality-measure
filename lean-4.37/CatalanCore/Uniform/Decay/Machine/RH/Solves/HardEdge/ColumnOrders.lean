module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.EmbeddingOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

/-- All right weights in the physical frame preserve the distinguished column. -/
theorem rawFrame_column_orders_point (p : Beta.Tuple) (m w d z : ℂ) (E : Mat)
    {B τ : ℝ} (hB : 1 ≤ B) (hτ : 0 ≤ τ)
    (hG : ∀ r : Fin 2, ‖scaledEdge m w r 0‖ ≤ B ∧ ‖scaledEdge m w r 1‖ ≤ B * τ) :
    ∀ r a, ‖rawFrame p m w d E z r a‖ ≤
      (256 * ‖E‖ * B * ‖embed02 (activeWeight p d z)‖ *
        ‖spectatorWeight p z‖ * ‖decoupleInverse (Beta.z₂ z ^ (2 * p.g))‖) *
        (if a = 2 then τ else 1) := by
  let A := embed02 (activeWeight p d z)
  let S := spectatorWeight p z
  let R := decoupleInverse (Beta.z₂ z ^ (2 * p.g))
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hA : ∀ r a : Fin 4, (r = 2 ↔ a = 2) ∨ A r a = 0 := by
    intro r a
    fin_cases r <;> fin_cases a <;> norm_num [A, embed02, activeWeight]
  have hS : ∀ r a : Fin 4, (r = 2 ↔ a = 2) ∨ S r a = 0 := by
    intro r a
    fin_cases r <;> fin_cases a <;> norm_num [S, spectatorWeight, Matrix.diagonal_apply]
  have hR : ∀ r a : Fin 4, (r = 2 ↔ a = 2) ∨ R r a = 0 := by
    intro r a
    fin_cases r <;> fin_cases a <;> norm_num [R, decoupleInverse]
  have h0 := embed02_column_orders (scaledEdge m w) hB hτ hG
  have h1 := column_orders_mul_preserving (embed02 (scaledEdge m w)) A B hB0 τ h0 hA
  have h2 := column_orders_mul_preserving (embed02 (scaledEdge m w) * A) S
    (4 * B * ‖A‖) (by positivity) τ h1 hS
  have h3 := column_orders_mul_preserving ((embed02 (scaledEdge m w) * A) * S) R
    (4 * (4 * B * ‖A‖) * ‖S‖) (by positivity) τ h2 hR
  have h4 := column_orders_mul_left E (((embed02 (scaledEdge m w) * A) * S) * R)
    (4 * (4 * (4 * B * ‖A‖) * ‖S‖) * ‖R‖) (by positivity) _ h3
  intro r a
  have heq : rawFrame p m w d E z = E * (((embed02 (scaledEdge m w) * A) * S) * R) := by
    simp only [rawFrame, embed02_mul, A, S, R, Matrix.mul_assoc]
  rw [heq]
  convert h4 r a using 1 <;> dsimp [A, S, R] <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
