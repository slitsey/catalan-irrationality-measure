module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowKit

/-! # Beta B0 rows: feasibility consequences on the ordered plus bounds -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The ordered plus bounds `u ≤ v ≤ w` of a feasible point, with the facts the row proofs use. -/
theorem betaB0_Es_facts {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) :
    betaEσ σ e 0 ≤ betaEσ σ e 1 ∧ betaEσ σ e 1 ≤ betaEσ σ e 2 ∧
    betaEσ σ e 0 + betaEσ σ e 1 + betaEσ σ e 2 = e 0 + e 1 + e 2 ∧
    betaEσ σ e 0 ≤ 1 / 2 ∧ 1 / 2 < betaEσ σ e 2 ∧ betaEσ σ e 1 - betaEσ σ e 0 ≤ 1 / 2 ∧
    (σ.getLast? = some 0 → 1 / 2 ≤ betaEσ σ e 1) ∧ (σ.head? = some 0 → betaEσ σ e 1 ≤ 1 / 2) := by
  have hσ := hF.plus
  have hs := hF.sorted
  have hp := hF.e_pair
  have hz := hF.e_zero
  simp only [betaPlusOrders, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [betaEσ, and_assoc, ← le_iff_lt_or_eq] at hs ⊢ <;>
    rcases hs with ⟨h1, h2, h3⟩ <;>
    rcases hp with ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩ <;>
    (repeat' apply And.intro) <;> intros <;> linarith

end

end CatalanCore.Uniform.Content.Generic.UR
