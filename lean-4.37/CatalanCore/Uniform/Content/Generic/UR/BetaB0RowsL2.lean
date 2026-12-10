module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsA
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsWit
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Spike
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdF

/-! # Beta B0 rows: the cases `ℓ = 2`

* `(i, m) = (0, false)`: the row is below `F_C(X)` (the calibrated spike), which is below the
  retained `F_C` of a maximal active range containing `{k | X ⊆ A_k}`, or below `R_1` when no
  fibre contains `X`.
* `(i, m) = (0, true)`: replacing the minus label by the least plus covector raises the affine part
  by `w - u - 1/2 ≥ 0`; the result is the case `ℓ + i = 3`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The gap `w - u ≥ 1/2`. -/
theorem betaB0_Es_gap {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) : 1 / 2 ≤ betaEσ σ e 2 - betaEσ σ e 0 := by
  have hσ := hF.plus
  have hs := hF.sorted
  have hp := hF.e_pair
  have hz := hF.e_zero
  simp only [betaPlusOrders, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [betaEσ, and_assoc, ← le_iff_lt_or_eq] at hs ⊢ <;>
    rcases hs with ⟨h1, h2, h3⟩ <;>
    rcases hp with ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩ <;>
    linarith

/-- `ℓ = 2, (i, m) = (0, true)`: below the row `(1, false)`, then the case `ℓ + i = 3`. -/
theorem betaB0_domL2_G {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow)
    (hn : X.card + 3 = d) :
    betaIdxValR d π σ (.f2 X 0 true) I e ≤ betaB0Max d π σ I e := by
  have hgap := betaB0_Es_gap hF
  have ht : X.card + ((0 : Fin 4).val + betaB0B true) < d := by simp [betaB0B]; omega
  have ht' : X.card + ((1 : Fin 4).val + betaB0B false) < d := by simp [betaB0B]; omega
  refine le_trans ?_ (betaB0_domA hF hd X 1 false ht' (by simp [betaB0B]; omega))
  rw [betaB0_f2_val_lt hF hd X 0 true ht, betaB0_f2_val_lt hF hd X 1 false ht']
  have hz : ((0 : Fin 4).val + betaB0B true) = 1 := by simp [betaB0B]
  have hz' : ((1 : Fin 4).val + betaB0B false) = 1 := by simp [betaB0B]
  have hl : d - (X.card + 1) = 2 := by omega
  rw [hz, hz', hl]
  have h3 := hF.e_minus
  obtain ⟨huv, hvw, hsum, hu, hw, hvu, -, -⟩ := betaB0_Es_facts hF
  simp [betaB0Kap, betaB0B, h3]
  linarith

end

end CatalanCore.Uniform.Content.Generic.UR
