module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.InverseOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

theorem rawFrame_inverse_orders_point (p : Beta.Tuple) {m w d z : ℂ} (E : Mat)
    (hm : m ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (hs0 : Beta.sq z ≠ 0)
    {B τ : ℝ} (hB : 1 ≤ B) (hτ : 1 ≤ τ)
    (hq : ‖(Beta.z₂ z ^ p.g)⁻¹‖ ≤ B) (hdB : ‖d⁻¹‖ ≤ B)
    (hs : ‖(Beta.sq z * Beta.z₂ z ^ (-p.g))⁻¹‖ ≤ B ^ 2 * τ)
    (hA : ∀ a : Fin 2, ‖(scaledEdge m w)⁻¹ 0 a‖ ≤ B * τ ∧ ‖(scaledEdge m w)⁻¹ 1 a‖ ≤ B) :
    ∀ r a, ‖(rawFrame p m w d E z)⁻¹ r a‖ ≤
      (16 * ‖decouple (Beta.z₂ z ^ (2 * p.g))‖ * B ^ 2 * ‖E⁻¹‖) *
        (if r = 2 then 1 else τ) := by
  have hc := inverseCore_row_orders p ((scaledEdge m w)⁻¹) d z hB hτ hq hdB hs hA
  have hl := decouple_row_orders p z _ (B ^ 2) τ hc
  have hr := row_orders_mul_right _ E⁻¹
    (4 * ‖decouple (Beta.z₂ z ^ (2 * p.g))‖ * B ^ 2) (by positivity) _ hl
  intro r a
  rw [rawFrame_inverse_core p E hm hw hd hs0]
  convert hr r a using 1 <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
