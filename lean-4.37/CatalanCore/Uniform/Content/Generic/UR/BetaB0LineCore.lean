module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0LinePure
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0LineRange

/-! # Beta B0 lines: the witness route

A line `(ε, X, m)` whose range bonus is nonzero lies in a maximal free range of size `s`, and the
retained line on the first `s` common free rows has at least its value.  If the bonus vanishes the
value is the pure remainder.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The value of a line at a feasible point, in terms of the sorted plus bound `m`. -/
def betaLineL (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ)
    (ε : Bool) (X : Finset BetaModelRow) (m : ℕ) : ℝ :=
  betaK d π I (betaLineN ε) - (if ε then 0 else 1 / 2) - (e 0 + e 1 + e 2 - betaEσ σ e m) +
    betaLineBonus d π I (betaLineN ε) X

theorem betaLine_val_m {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (ε : Bool) (w : List BetaModelRow) (m : ℕ) :
    betaIdxValR d π σ ((BetaB0Idx.line ε w m).toIdx σ) I e = betaLineL d π σ I e ε w.toFinset m :=
  betaLine_val d π σ I e hF ε _ _ _

/-- The pure remainder at any pivot position `m < 3`. -/
theorem betaLine_pure_m (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (ε : Bool) (m : ℕ) (hm : m < 3) :
    betaK d π I (betaLineN ε) - (if ε then 0 else 1 / 2) - (e 0 + e 1 + e 2 - betaEσ σ e m) ≤
      betaB0Max d π σ I e := by
  obtain ⟨hu, hv, hS, -⟩ := betaB0_Es_facts hF
  have h := betaLine_pure hPure hF ε
  have hm' : betaEσ σ e m ≤ betaEσ σ e 2 := by
    interval_cases m <;> linarith
  linarith

theorem betaLine_wit_route (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (ε : Bool) (m : ℕ) (hm : m < 3)
    (X : Finset BetaModelRow) (s : ℕ) (hs : s ≤ X.card)
    (hmem : ∀ w ∈ betaB0Wit (betaB0FreeL (betaB0Sig d π σ)) s,
      BetaB0Idx.line ε w m ∈ betaB0Idx (betaB0Sig d π σ)) :
    betaLineL d π σ I e ε X m ≤ betaB0Max d π σ I e := by
  by_cases hex : ∃ k : Fin 5, X ⊆ betaModelRows \ betaActiveAfter π k ∧
      (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (betaLineN ε : ℤ)
  · obtain ⟨k0, hk0, -⟩ := hex
    obtain ⟨w, hw, -, -, hcov⟩ := betaB0_free_cover d π σ s X hs k0 hk0
    have h1 := betaB0_le_max d π σ I e (hmem w hw)
    rw [betaLine_val_m hF] at h1
    refine le_trans ?_ h1
    unfold betaLineL
    have := betaLineBonus_mono d π I hF.I_nonneg (betaLineN ε) X w.toFinset hcov
    linarith
  · push_neg at hex
    have h0 : betaLineBonus d π I (betaLineN ε) X = 0 :=
      betaLineBonus_zero_of_none d π I _ X fun k hk => by
        have := hex k hk.1
        omega
    unfold betaLineL
    rw [h0, add_zero]
    exact betaLine_pure_m hPure hF ε m hm

end

end CatalanCore.Uniform.Content.Generic.UR
