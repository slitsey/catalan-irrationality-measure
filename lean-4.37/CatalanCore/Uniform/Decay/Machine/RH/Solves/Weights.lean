module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Proof

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
namespace Solves

/-- Analytic nonzero physical weights on each open interval. -/
theorem weights_analytic {P : Parameters} (C : Curve P) (o : Offset P) (parity : Fin 2)
    (κ t : ℂ) (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) :
    ∀ I, ∀ x ∈ C.interval I, ∀ a,
      AnalyticAt ℂ (weights P o parity κ t I a) x ∧ weights P o parity κ t I a x ≠ 0 := by
  exact Weights.weights_analytic_proof C.toEnds P o parity κ t hκ ht

/-- The product of the four physical weights has constant absolute value one. -/
theorem weights_product {P : Parameters} (C : Curve P) (o : Offset P) (parity : Fin 2)
    (κ t : ℂ) (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) :
    ∀ I, ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ x ∈ C.interval I, ∏ a, weights P o parity κ t I a x = d := by
  exact Weights.weights_product_proof C.toEnds P o parity κ t hκ ht

/-- Changing the gap and positive-ray characters fixes the left band and twists the right band
by t'/t; these are exactly the hypotheses used by finite_bad_phases. -/
theorem weights_relative (P : Parameters) (o : Offset P) (parity : Fin 2) (κ κ' t t' : ℂ)
    (hκ : ‖κ‖ = 1) (hκ' : ‖κ'‖ = 1) (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1) :
    ∃ u : Fin 9 → Fin 4 → ℂ, (∀ I a, ‖u I a‖ = 1) ∧
      (∀ I a z, weights P o parity κ' t' I a z = u I a * weights P o parity κ t I a z) ∧
      (u 1 0 = 1 ∧ u 1 2 = 1) ∧ (u 7 0 = (t' / t)⁻¹ ∧ u 7 2 = t' / t) := by
  exact Weights.weights_relative_proof P o parity κ κ' t t' hκ hκ' ht ht'

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
