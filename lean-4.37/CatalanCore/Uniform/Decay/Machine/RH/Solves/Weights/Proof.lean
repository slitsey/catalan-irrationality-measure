module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Analytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Product

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

open CatalanMeasure.Parametric

/-- The relative-character field required by the limiting model. -/
theorem weights_relative_proof (P : Parameters) (o : Offset P) (parity : Fin 2) (κ κ' t t' : ℂ)
    (hκ : ‖κ‖ = 1) (hκ' : ‖κ'‖ = 1) (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1) :
    ∃ u : Fin 9 → Fin 4 → ℂ, (∀ I a, ‖u I a‖ = 1) ∧
      (∀ I a z, weights P o parity κ' t' I a z = u I a * weights P o parity κ t I a z) ∧
      (u 1 0 = 1 ∧ u 1 2 = 1) ∧ (u 7 0 = (t' / t)⁻¹ ∧ u 7 2 = t' / t) := by
  refine ⟨relativePhases κ κ' t t', relativePhases_norm κ κ' t t' hκ hκ' ht ht',
    weights_relative_eq P o parity κ κ' t t' (ne_zero_of_norm_eq_one hκ)
      (ne_zero_of_norm_eq_one hκ') (ne_zero_of_norm_eq_one ht), ?_, ?_⟩
  · constructor <;> simp [relativePhases]
  · constructor <;> simp [relativePhases]

#print axioms weights_relative_proof
#print axioms weights_analytic_proof
#print axioms weights_product_proof
#print axioms sq_eq_leftSq

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights
