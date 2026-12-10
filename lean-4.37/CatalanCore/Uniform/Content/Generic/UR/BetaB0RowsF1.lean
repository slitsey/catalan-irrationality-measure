module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Ret2
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Minus

/-! # Beta B0: domination of the forced `f1` rows (BB-pure, BB-chain; the `BP3` atoms included)

`BetaB0DomF1`: every admitted atom `f1 X i m r` is at most the B0 maximum at every feasible point.

Paper (B0-CORRECTED-THEOREM, forced rows), with `k = |X|`, `z = i + m`:

* `r = 0`: the full row `R₀ = f2 ∅ 0 false` (BP3);
* `k ≥ d`: the value is that of a pure covector row `f2 ∅ p m'` (`BetaB0F1Ge`);
* `k < d`, `m = true`: dominated by `(X, i, false, r - 1)` (the minus costs one; `BetaB0F1Minus`);
* `k < d`, `m = false`, `r ≥ 1`: `(d - k, i, r) = (1,2,1), (1,3,1)` give `F_A`, `(1,3,2)` gives
  `F_B(rows \ X)`, `(2,3,1)` gives `F_C` (`BetaB0F1Cases`), each below a retained fibre/range atom
  or a pure row (`BetaB0F1Ret`, `BetaB0F1Ret2`, `BetaB0F1Range`).

Peer facts are explicit hypotheses: the closed forms `BetaB0IdPure`, `BetaB0IdFA`, `BetaB0IdFB`,
`BetaB0IdFC`, and the domination of the pure covector rows `f2 ∅ p m'` (a case of `BetaB0DomF2`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0F1_lt_false (hPure : BetaB0IdPure) (hFA : BetaB0IdFA) (hFB : BetaB0IdFB)
    (hFC : BetaB0IdFC) (hF2 : ∀ (p : Fin 4) (m' : Bool), BetaB0Dom (.f2 ∅ p m'))
    {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ} {e : Fin 4 → ℝ}
    (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4) (r : ℕ)
    (hρ : X.card < d) (hrs : r ≤ betaB0F1s d X.card i.val) :
    betaIdxValR d π σ (.f1 X i false r) I e ≤ betaB0Max d π σ I e := by
  by_cases hr0 : r = 0
  · subst hr0
    exact (betaB0F1_zero hPure hF hd X i false hρ).trans (betaB0F1_pure_le hF hd hF2 0 false)
  · have hi := i.isLt
    unfold betaB0F1s at hrs
    have hcls : (X.card + 1 = d ∧ i.val = 2 ∧ r = 1) ∨ (X.card + 1 = d ∧ i.val = 3 ∧ r = 1) ∨
        (X.card + 1 = d ∧ i.val = 3 ∧ r = 2) ∨ (X.card + 2 = d ∧ i.val = 3 ∧ r = 1) := by
      omega
    rcases hcls with ⟨hX, hi2, rfl⟩ | ⟨hX, hi2, rfl⟩ | ⟨hX, hi2, rfl⟩ | ⟨hX, hi2, rfl⟩
    · exact (betaB0F1_A121 hF hd X i hi2 hX).trans (betaB0F1_FA_le hPure hFA hF2 hF hd X hX)
    · exact (betaB0F1_A131 hF hd X i hi2 hX).trans (betaB0F1_FA_le hPure hFA hF2 hF hd X hX)
    · exact (betaB0F1_A132 hF hd X i hi2 hX).trans (betaB0F1_FB_le hPure hFB hF2 hF hd X hX)
    · exact (betaB0F1_A231 hF hd X i hi2 hX).trans (betaB0F1_FC_le hPure hFC hF2 hF hd X hX)

/-- **`BetaB0DomF1`**: the forced rows are dominated by the B0 family. -/
theorem betaB0DomF1_of (hPure : BetaB0IdPure) (hFA : BetaB0IdFA) (hFB : BetaB0IdFB)
    (hFC : BetaB0IdFC) (hF2 : ∀ (p : Fin 4) (m' : Bool), BetaB0Dom (.f2 ∅ p m')) :
    BetaB0DomF1 := by
  intro X i m r d π σ I e hF hadm
  obtain ⟨hd, -, hrs⟩ := hadm
  have hd' : 4 ≤ d := hd
  have hrs' : r ≤ betaB0F1s d X.card (betaB0F1z i m) := by
    rw [← betaB0F1_admit_s hF.plus X i m]; exact hrs
  by_cases hk : d ≤ X.card
  · have hrz : r ≤ betaB0F1z i m := by unfold betaB0F1s at hrs'; omega
    obtain ⟨p, m', h⟩ := betaB0F1_ge hPure hF hd' X i m r hk hrz
    exact h.trans (betaB0F1_pure_le hF hd' hF2 p m')
  · have hk' : X.card < d := by omega
    cases m
    · exact betaB0F1_lt_false hPure hFA hFB hFC hF2 hF hd' X i r hk'
        (by simpa [betaB0F1z] using hrs')
    · cases r with
      | zero =>
        exact (betaB0F1_zero hPure hF hd' X i true hk').trans (betaB0F1_pure_le hF hd' hF2 0 false)
      | succ r' =>
        refine (betaB0F1_minus_le hF hd' X i r' hk' hrs').trans ?_
        refine betaB0F1_lt_false hPure hFA hFB hFC hF2 hF hd' X i r' hk' ?_
        have hzt : betaB0F1z i true = i.val + 1 := by simp [betaB0F1z]
        rw [hzt] at hrs'
        unfold betaB0F1s at hrs' ⊢
        omega

end

end CatalanCore.Uniform.Content.Generic.UR
