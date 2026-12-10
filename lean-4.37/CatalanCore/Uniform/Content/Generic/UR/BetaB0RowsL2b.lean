module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsL2

/-! # Beta B0 rows: the case `ℓ = 2`, `(i, m) = (0, false)` -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0_plus_length : ∀ σ ∈ betaPlusOrders, σ.length = 3 := by decide

/-- `F_C` is monotone in the witness. -/
theorem betaB0_FC_mono {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X W : Finset BetaModelRow)
    (h : ∀ k : Fin 5, X ⊆ betaActiveAfter π k → W ⊆ betaActiveAfter π k) :
    betaFC d π σ I e X ≤ betaFC d π σ I e W := by
  unfold betaFC
  have : ∑ k, (if X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0) ≤
      ∑ k, (if W ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hX : X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2
    · rw [if_pos hX, if_pos ⟨h k hX.1, hX.2.1, hX.2.2⟩]
    · rw [if_neg hX]
      split_ifs
      · exact hF.I_nonneg k
      · exact le_rfl
  linarith

theorem betaB0_domL2_F {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow)
    (hn : X.card + 2 = d) :
    betaIdxValR d π σ (.f2 X 0 false) I e ≤ betaB0Max d π σ I e := by
  by_cases hex : ∃ k : Fin 5, X ⊆ betaActiveAfter π k
  · obtain ⟨k0, hk0⟩ := hex
    have hsp := betaB0_spike_l2j0 d π σ I e hF hd X hn
    let s : Fin 5 → List BetaModelRow := fun k => betaB0Active π k
    have hs : ∀ k, (s k).toFinset = betaActiveAfter π k := fun k => betaB0Active_eq π k
    have hlist : List.ofFn s = betaB0Act (betaB0Sig d π σ) := rfl
    obtain ⟨w, hw, hwk⟩ := betaB0_wit_exists s X
      (fun a b c hab hbc ha hc => by
        rw [hs] at ha hc ⊢
        exact betaActive_convex_sub π _ hab hbc ha hc)
      ⟨k0, by rw [hs]; exact hk0⟩
    rw [hlist] at hw
    have hwc : X.card = d - 2 := by omega
    rw [hwc] at hw
    obtain ⟨hlen, hnd⟩ := betaB0Wit_spec _ _ hw
    have hcard : w.toFinset.card = d - 2 := by rw [List.toFinset_card_of_nodup hnd]; exact hlen
    have hmem := betaB0_mem_FC π σ hw
    have h1 := betaB0_le_max (I := I) (e := e) hmem
    have h3 : σ.take (2 + 1) = σ := List.take_of_length_le (by
      rw [betaB0_plus_length σ hF.plus])
    simp only [BetaB0Idx.toIdx, h3] at h1
    rw [betaB0IdFC d π σ I e hF w.toFinset (by omega)] at h1
    refine le_trans hsp (le_trans (betaB0_FC_mono hF X w.toFinset fun k hk => ?_) h1)
    have := hwk k (by rw [hs]; exact hk)
    rwa [hs] at this
  · obtain ⟨huv, hvw, hsum, hu, hw, hvu, -, -⟩ := betaB0_Es_facts hF
    have h3 := hF.e_minus
    have ht : X.card + ((0 : Fin 4).val + betaB0B false) < d := by simp [betaB0B]; omega
    have hz1 : 1 + betaB0B false < d := by simp [betaB0B]; omega
    have h := betaB0_le_max (I := I) (e := e) (betaB0_mem_R1 π σ hd)
    simp only [BetaB0Idx.toIdx, List.toFinset_nil] at h
    refine le_trans ?_ h
    rw [betaB0_f2_val_lt hF hd X 0 false ht, betaB0_pure_val hF hd 1 false (by simpa using hz1)]
    have hz : ((0 : Fin 4).val + betaB0B false) = 0 := by simp [betaB0B]
    have hz' : ((1 : Fin 4).val + betaB0B false) = 1 := by simp [betaB0B]
    have hl : d - (X.card + 0) = 2 := by omega
    rw [hz, hz', hl]
    have hρ : betaB0Rho d π I 0 (fun k => (X \ betaActiveAfter π k).card) ≤
        betaB0Rho d π I 1 (fun _ => 0) := by
      unfold betaB0Rho
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hF.I_nonneg k)
      have hk : ¬ X ⊆ betaActiveAfter π k := fun hk => hex ⟨k, hk⟩
      have hpos : 1 ≤ (X \ betaActiveAfter π k).card := by
        rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        exact hk
      beta_reduce
      exact_mod_cast max_le_max (by omega) le_rfl
    simp [betaB0Kap, betaB0B, h3]
    linarith

end

end CatalanCore.Uniform.Content.Generic.UR
