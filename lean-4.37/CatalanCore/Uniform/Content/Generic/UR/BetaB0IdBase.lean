module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Closed

/-! # Beta B0 Id: shared infrastructure for the seven identity Props

Sum assembly over the five fibres, the feasibility consequences (mean, plus-order permutation),
and the clean `valR` of the combined line and plane atoms. -/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaIdModelRows_card : betaModelRows.card = 6 := by decide

theorem betaIdCard_le (A : Finset BetaModelRow) : A.card ≤ 6 := by
  rw [← betaIdModelRows_card]
  exact card_le_card (fun j _ => betaModelRows_mem j)

/-- Pointwise sum assembly with an indicator. -/
theorem betaId_assemble (I c m t : Fin 5 → ℝ) (P : Fin 5 → Prop) [DecidablePred P] (K : ℝ)
    (hI : ∑ k, I k = 1) (h : ∀ k, t k = c k + m k + (if P k then 1 else 0) + K) :
    ∑ k, I k * t k = (∑ k, I k * c k) + (∑ k, I k * m k) + (∑ k, if P k then I k else 0) + K := by
  have : ∀ k, I k * t k = I k * c k + I k * m k + (if P k then I k else 0) + I k * K := by
    intro k; rw [h k]; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hI, one_mul]

/-- Pointwise sum assembly without an indicator. -/
theorem betaId_assemble' (I c m t : Fin 5 → ℝ) (K : ℝ)
    (hI : ∑ k, I k = 1) (h : ∀ k, t k = c k + m k + K) :
    ∑ k, I k * t k = (∑ k, I k * c k) + (∑ k, I k * m k) + K := by
  have : ∀ k, I k * t k = I k * c k + I k * m k + I k * K := by
    intro k; rw [h k]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hI, one_mul]

theorem betaId_Es_sum {σ : List (Fin 3)} (h : σ ∈ betaPlusOrders) (e : Fin 4 → ℝ) :
    betaEs σ e 0 + betaEs σ e 1 + betaEs σ e 2 = e 0 + e 1 + e 2 := by
  simp only [betaPlusOrders, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [betaEs, betaEσ] <;> ring

end

end CatalanCore.Uniform.Content.Generic.UR
