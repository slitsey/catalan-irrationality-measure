module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Range
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Cases

/-! # Beta B0, `f1` rows: the closed forms `F_A, F_B, F_C` are below the B0 maximum

`F_A(X)`, `F_B(rows \ X)`, `F_C(X)` are bounded by a retained atom: the exact fibre atom, or the
witness of a maximal range (`betaB0F1_wit_exists`), or, with no fibre, a pure covector row.
Peer facts are explicit hypotheses: `BetaB0IdPure`, `BetaB0IdFA`, `BetaB0IdFB`, `BetaB0IdFC` and
the domination of the pure rows `f2 ∅ p m'`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL CatalanCore.Uniform.Content.Generic.Eval

noncomputable section

theorem betaB0F1_sigma_len : ∀ σ ∈ betaPlusOrders, σ.length = 3 := by decide

theorem betaB0F1_act_getD (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (i : ℕ) (hi : i < 5) :
    (betaB0Act (betaB0Sig d π σ)).getD i [] = betaB0Active π ⟨i, hi⟩ := by
  interval_cases i <;> rfl

theorem betaB0F1_free_getD (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (i : ℕ) (hi : i < 5) :
    (betaB0FreeL (betaB0Sig d π σ)).getD i [] = betaB0Diff betaB0Rows (betaB0Active π ⟨i, hi⟩) := by
  interval_cases i <;> rfl

theorem betaB0F1_mem_act (π : List (Fin 4)) (i : Fin 5) (r : BetaModelRow) :
    r ∈ betaB0Active π i ↔ r ∈ betaActiveAfter π i := by
  rw [← betaB0Active_eq, List.mem_toFinset]

theorem betaB0F1_mem_diff (π : List (Fin 4)) (i : Fin 5) (r : BetaModelRow) :
    r ∈ betaB0Diff betaB0Rows (betaB0Active π i) ↔ r ∉ betaActiveAfter π i := by
  unfold betaB0Diff
  simp only [List.mem_filter, decide_eq_true_eq, betaB0F1_mem_act]
  exact ⟨fun h => h.2, fun h => ⟨betaB0F1_rows_all r, h⟩⟩

/-- The pure rows are below the B0 maximum. -/
theorem betaB0F1_pure_le {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d)
    (hF2 : ∀ (p : Fin 4) (m' : Bool), BetaB0Dom (.f2 ∅ p m')) (p : Fin 4) (m' : Bool) :
    betaIdxValR d π σ (.f2 ∅ p m') I e ≤ betaB0Max d π σ I e :=
  hF2 p m' d π σ I e hF hd

/-! ### `F_A` -/

theorem betaB0F1_FA_le (hPure : BetaB0IdPure) (hFA : BetaB0IdFA)
    (hF2 : ∀ (p : Fin 4) (m' : Bool), BetaB0Dom (.f2 ∅ p m'))
    {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ} {e : Fin 4 → ℝ}
    (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (hX : X.card + 1 = d) :
    betaFA d π σ I e X ≤ betaB0Max d π σ I e := by
  obtain ⟨s1, -, -, -, -⟩ := betaB0F1_sorted hF
  by_cases hex : ∃ kk, betaActiveAfter π kk = X
  · obtain ⟨kk, hkk⟩ := hex
    have hnd := betaB0Active_nodup π kk
    have hcard : (betaB0Active π kk).toFinset.card = X.card := by
      rw [betaB0Active_eq, hkk]
    have hlen : (betaB0Active π kk).length + 1 = d := by
      rw [← List.toFinset_card_of_nodup hnd, hcard]; exact hX
    have hmem : BetaB0Idx.plane true (betaB0Active π kk) 1 ∈ betaB0Idx (betaB0Sig d π σ) := by
      unfold betaB0Idx
      refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      unfold betaB0Fibre
      refine List.mem_flatMap.mpr ⟨betaB0Active π kk, ?_, ?_⟩
      · simp only [betaB0Act, betaB0Sig]
        fin_cases kk <;> simp
      · rw [if_pos (show (betaB0Active π kk).length + 1 = (betaB0Sig d π σ).dimension from hlen)]
        exact List.mem_append_left _ (List.mem_singleton_self _)
    have h1 := le_maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) hmem
    have h2 := hFA d π σ I e hF (betaB0Active π kk).toFinset (by rw [hcard]; exact hX)
    have h3 : betaIdxValR d π σ ((BetaB0Idx.plane true (betaB0Active π kk) 1).toIdx σ) I e =
        betaFA d π σ I e (betaB0Active π kk).toFinset := h2
    rw [betaB0Active_eq, hkk] at h3
    unfold betaB0Max
    linarith
  · simp only [not_exists] at hex
    have hmass : betaFibreMass π I (fun A => A = X) = 0 := by
      unfold betaFibreMass
      exact Finset.sum_eq_zero fun k _ => by rw [if_neg (hex k)]
    have h := hPure d π σ I e hF hd 1 false
    have hp := betaB0F1_pure_le hF hd hF2 1 false
    simp only [Fin.val_one, Finset.sum_range_one] at h
    unfold betaFA
    rw [hmass]
    simp only [Bool.false_eq_true, if_false, add_zero, Fin.val_one] at h
    unfold betaEs at s1 h ⊢
    unfold betaB0Max at hp ⊢
    unfold betaK at h ⊢
    simp only [Nat.cast_one] at h ⊢
    linarith

end

end CatalanCore.Uniform.Content.Generic.UR
