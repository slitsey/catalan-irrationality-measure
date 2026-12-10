module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0LineCore

/-! # Beta B0 lines: the six `(ε, m)` cases

`betaLineL ε X m ≤ betaB0Max` whenever `|X| + d + [ε] ≥ 8 + m` (the admission bound):
`m = 2` has no bonus; `m = 1, ε = 0` and `m = 0` run through the witness route; `m = 1, ε = 1` through
the exact fibre `D_L` (or `D_P` when `0` is `σ`-first); `d = 8, m = 0, ε = 1` reduces to `m = 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaLine_m2 (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (ε : Bool)
    (X : Finset BetaModelRow) (hx : 10 ≤ X.card + d + (if ε then 1 else 0)) :
    betaLineL d π σ I e ε X 2 ≤ betaB0Max d π σ I e := by
  have h0 : betaLineBonus d π I (betaLineN ε) X = 0 :=
    betaLineBonus_zero d π I _ X (by cases ε <;> simp [betaLineN] at hx ⊢ <;> omega)
  unfold betaLineL
  rw [h0, add_zero]
  exact betaLine_pure_m hPure hF ε 2 (by norm_num)

theorem betaLine_m1_false (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow)
    (hx : 9 ≤ X.card + d) : betaLineL d π σ I e false X 1 ≤ betaB0Max d π σ I e := by
  have hd8 := hF.dim.2
  refine betaLine_wit_route hPure hF false 1 (by norm_num) X (9 - d) (by omega) fun w hw => ?_
  have hw' : w ∈ _ := hw
  simp only [betaB0Sig] at hw'
  simp [betaB0Idx, betaB0Range, betaB0Sig, hw', hd8]

theorem betaLine_m0_false (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow)
    (hx : 8 ≤ X.card + d) : betaLineL d π σ I e false X 0 ≤ betaB0Max d π σ I e := by
  have hd8 := hF.dim.2
  refine betaLine_wit_route hPure hF false 0 (by norm_num) X (8 - d) (by omega) fun w hw => ?_
  have hw' : w ∈ _ := hw
  simp only [betaB0Sig] at hw'
  simp [betaB0Idx, betaB0Range, betaB0Sig, hw', hd8]

theorem betaLine_m0_true (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow)
    (hx : 7 ≤ X.card + d) (hd7 : d ≤ 7) :
    betaLineL d π σ I e true X 0 ≤ betaB0Max d π σ I e := by
  have hd2 := hF.dim.1
  refine betaLine_wit_route hPure hF true 0 (by norm_num) X (7 - d) (by omega) fun w hw => ?_
  have hw' : w ∈ _ := hw
  simp only [betaB0Sig] at hw'
  simp [betaB0Idx, betaB0Range, betaB0Sig, hw', hd7, hd2]

end

end CatalanCore.Uniform.Content.Generic.UR
