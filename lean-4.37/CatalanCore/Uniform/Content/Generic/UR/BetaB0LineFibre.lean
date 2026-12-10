module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0LineCore

/-! # Beta B0 lines: `ε = 1`, pivot position 1 (`D_L`, or `D_P` when `0` is `σ`-first)

The bonus is at most the exact-fibre mass of `A = rows \ X`; that fibre is an active set with
`|A| = d - 2`, retained as `D_L(A)` (value equal) or `D_P(A)` (peer identity `BetaB0IdDP`; it is
at least `D_L(A)` since `u + w ≥ v + 1/2` when `0` is `σ`-first).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaLine_head_last : ∀ σ ∈ betaPlusOrders, σ.head? = some 0 → σ.getLast? ≠ some 0 := by
  decide

theorem betaLine_m1_true (hPure : BetaB0IdPure) (hDP : BetaB0IdDP) {d : ℕ} {π : List (Fin 4)}
    {σ : List (Fin 3)} {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e)
    (X : Finset BetaModelRow) (hx : 8 ≤ X.card + d) :
    betaLineL d π σ I e true X 1 ≤ betaB0Max d π σ I e := by
  by_cases hex : ∃ k : Fin 5, X ⊆ betaModelRows \ betaActiveAfter π k ∧
      (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (betaLineN true : ℤ)
  · obtain ⟨k0, hk0, hc0⟩ := hex
    have hc0' : (d : ℤ) - ((betaActiveAfter π k0).card : ℤ) ≤ ((2 : ℕ) : ℤ) := by
      simpa [betaLineN] using hc0
    have hA : betaActiveAfter π k0 = betaModelRows \ X :=
      betaLine_fibre_eq d 2 X _ (by omega) hk0 hc0'
    have h1 := betaLine_card_disjoint X _ hk0
    have hcard : (betaActiveAfter π k0).card + 2 = d := by omega
    have hbonus := betaLineBonus_le_fibre d π I hF.I_nonneg (betaLineN true) X
      (by simp [betaLineN]; omega)
    have hXA : betaModelRows \ betaActiveAfter π k0 = X := by
      rw [hA]; exact Finset.sdiff_sdiff_eq_self (fun x _ => betaModelRows_mem x)
    have hlist : betaB0Active π k0 ∈ betaB0Act (betaB0Sig d π σ) := by
      fin_cases k0 <;> simp [betaB0Act, betaB0Sig]
    have hlen : (betaB0Active π k0).length = (betaActiveAfter π k0).card := by
      rw [← betaB0Active_eq, List.toFinset_card_of_nodup (betaB0Active_nodup π k0)]
    obtain ⟨hu, hv, hS, -⟩ := betaB0_Es_facts hF
    by_cases hB : σ.head? ≠ some 0
    · have hm : BetaB0Idx.line true (betaB0Diff betaB0Rows (betaB0Active π k0)) 1 ∈
          betaB0Idx (betaB0Sig d π σ) := by
        unfold betaB0Idx
        refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        unfold betaB0Fibre
        refine List.mem_flatMap.mpr ⟨betaB0Active π k0, hlist, ?_⟩
        simp [betaB0Sig, hB, hlen, hcard]
      have h1 := betaB0_le_max d π σ I e hm
      rw [betaLine_val_m hF] at h1
      have h2 : (betaB0Diff betaB0Rows (betaB0Active π k0)).toFinset = X := by
        rw [betaB0Diff_eq, betaB0Rows_toFinset, betaB0Active_eq]; exact hXA
      rw [h2] at h1
      exact h1
    · have hB' : σ.head? = some 0 := not_not.mp hB
      have hA' := betaLine_head_last σ hF.plus hB'
      have hm : BetaB0Idx.plane false (betaB0Active π k0) 1 ∈ betaB0Idx (betaB0Sig d π σ) := by
        unfold betaB0Idx
        refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        unfold betaB0Fibre
        refine List.mem_flatMap.mpr ⟨betaB0Active π k0, hlist, ?_⟩
        simp [betaB0Sig, hA', hlen, hcard]
      have h1 := betaB0_le_max d π σ I e hm
      have hfin : (betaB0Active π k0).toFinset = betaActiveAfter π k0 := betaB0Active_eq π k0
      have h2 := hDP d π σ I e hF (betaB0Active π k0).toFinset (by rw [hfin]; exact hcard)
      have h3 : betaIdxValR d π σ ((BetaB0Idx.plane false (betaB0Active π k0) 1).toIdx σ) I e =
          betaIdxValR d π σ (.plane false (betaB0Active π k0).toFinset (σ.take 2).toFinset
            (σ[1]?.getD 0)) I e := rfl
      rw [h3, h2, hfin, hA] at h1
      have hhead := (betaLine_es_extra hF).2 hB'
      unfold betaLineL
      unfold betaDP betaEs at h1
      simp only [betaLineN, ite_true] at hbonus ⊢
      linarith
  · push_neg at hex
    have h0 : betaLineBonus d π I (betaLineN true) X = 0 :=
      betaLineBonus_zero_of_none d π I _ X fun k hk => by
        have := hex k hk.1
        omega
    unfold betaLineL
    rw [h0, add_zero]
    exact betaLine_pure_m hPure hF true 1 (by norm_num)

end

end CatalanCore.Uniform.Content.Generic.UR
