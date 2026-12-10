module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Ret

/-! # Beta B0, `f1` rows: `F_B(rows \ X)` and `F_C(X)` are below the B0 maximum -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL CatalanCore.Uniform.Content.Generic.Eval

noncomputable section

theorem betaB0F1_FB_le (hPure : BetaB0IdPure) (hFB : BetaB0IdFB)
    (hF2 : ∀ (p : Fin 4) (m' : Bool), BetaB0Dom (.f2 ∅ p m'))
    {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ} {e : Fin 4 → ℝ}
    (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (hX : X.card + 1 = d) :
    betaFB d π σ I e (betaModelRows \ X) ≤ betaB0Max d π σ I e := by
  obtain ⟨s1, s2, -, -, s5⟩ := betaB0F1_sorted hF
  have hX6 := betaIdCard_le X
  have hWc : (betaModelRows \ X).card = 7 - d := by rw [betaId_free_card]; omega
  by_cases hex : ∃ kk, betaModelRows \ X ⊆ betaModelRows \ betaActiveAfter π kk
  · obtain ⟨kk, hkk⟩ := hex
    have hconv : ∀ a b c : ℕ, a ≤ b → b ≤ c → c < 5 → ∀ r,
        r ∈ (betaB0FreeL (betaB0Sig d π σ)).getD a [] →
        r ∈ (betaB0FreeL (betaB0Sig d π σ)).getD c [] →
        r ∈ (betaB0FreeL (betaB0Sig d π σ)).getD b [] := by
      intro a b c hab hbc hc r h1 h3
      rw [betaB0F1_free_getD d π σ a (by omega), betaB0F1_mem_diff] at h1
      rw [betaB0F1_free_getD d π σ c hc, betaB0F1_mem_diff] at h3
      rw [betaB0F1_free_getD d π σ b (by omega), betaB0F1_mem_diff]
      exact betaB0F1_free_conv π (a := ⟨a, by omega⟩) (b := ⟨b, by omega⟩) (c := ⟨c, hc⟩)
        hab hbc r h1 h3
    have hT : ∀ r ∈ (betaModelRows \ X),
        r ∈ (betaB0FreeL (betaB0Sig d π σ)).getD kk.val [] := by
      intro r hr
      rw [betaB0F1_free_getD d π σ kk.val kk.isLt, betaB0F1_mem_diff]
      exact (Finset.mem_sdiff.mp (hkk hr)).2
    obtain ⟨w, hw, hall⟩ := betaB0F1_wit_exists (betaB0FreeL (betaB0Sig d π σ)) (by
        simp [betaB0FreeL, betaB0Act]) hconv (7 - d) _ hWc kk.val kk.isLt hT
    obtain ⟨hwl, hwnd⟩ := betaB0Wit_spec _ _ hw
    have hwc : w.toFinset.card + d = 7 := by
      rw [List.toFinset_card_of_nodup hwnd, hwl]; omega
    have hmem : BetaB0Idx.line true w 0 ∈ betaB0Idx (betaB0Sig d π σ) := by
      unfold betaB0Idx betaB0Range
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ?_)))
      have hc0 : 2 ≤ d ∧ d ≤ 7 := ⟨by omega, by omega⟩
      have hc : 2 ≤ (betaB0Sig d π σ).dimension ∧ (betaB0Sig d π σ).dimension ≤ 7 := hc0
      rw [if_pos hc]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    have h1 := le_maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) hmem
    have h2 := hFB d π σ I e hF w.toFinset hwc
    have h3 : betaIdxValR d π σ ((BetaB0Idx.line true w 0).toIdx σ) I e =
        betaFB d π σ I e w.toFinset := by
      have : (BetaB0Idx.line true w 0).toIdx σ =
          .line true w.toFinset σ.toFinset (σ[0]?.getD 0) := by simp [BetaB0Idx.toIdx]
      rw [this]; exact h2
    have hbonus : ∑ k, (if betaModelRows \ X ⊆ betaModelRows \ betaActiveAfter π k ∧
          1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0) ≤
        ∑ k, (if w.toFinset ⊆ betaModelRows \ betaActiveAfter π k ∧
          1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hc : betaModelRows \ X ⊆ betaModelRows \ betaActiveAfter π k ∧
          1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2
      · rw [if_pos hc]
        have hsub : w.toFinset ⊆ betaModelRows \ betaActiveAfter π k := by
          intro r hr
          have hall' := hall k.val k.isLt (fun r' hr' => by
            rw [betaB0F1_free_getD d π σ k.val k.isLt, betaB0F1_mem_diff]
            exact (Finset.mem_sdiff.mp (hc.1 hr')).2) r (by simpa using hr)
          rw [betaB0F1_free_getD d π σ k.val k.isLt, betaB0F1_mem_diff] at hall'
          exact Finset.mem_sdiff.mpr ⟨betaModelRows_mem r, hall'⟩
        rw [if_pos ⟨hsub, hc.2⟩]
      · rw [if_neg hc]
        split_ifs
        · exact hF.I_nonneg k
        · exact le_rfl
    have hFBle : betaFB d π σ I e (betaModelRows \ X) ≤ betaFB d π σ I e w.toFinset := by
      unfold betaFB
      linarith
    unfold betaB0Max
    linarith
  · simp only [not_exists] at hex
    have hmass : ∑ k, (if betaModelRows \ X ⊆ betaModelRows \ betaActiveAfter π k ∧
          1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [if_neg (fun h => hex k h.1)]
    have h := hPure d π σ I e hF hd 1 true
    have hp := betaB0F1_pure_le hF hd hF2 1 true
    simp only [Fin.val_one, Finset.sum_range_one, if_true] at h
    unfold betaFB
    rw [hmass]
    unfold betaEs at s1 s2 s5 h ⊢
    unfold betaB0Max at hp ⊢
    unfold betaK at h ⊢
    try simp only [Nat.cast_ofNat, Nat.cast_one] at h
    try simp only [Nat.cast_ofNat, Nat.cast_one] at ⊢
    simp only [Nat.cast_add, Nat.cast_one] at h
    norm_num at h
    linarith

theorem betaB0F1_FC_le (hPure : BetaB0IdPure) (hFC : BetaB0IdFC)
    (hF2 : ∀ (p : Fin 4) (m' : Bool), BetaB0Dom (.f2 ∅ p m'))
    {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ} {e : Fin 4 → ℝ}
    (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (hX : X.card + 2 = d) :
    betaFC d π σ I e X ≤ betaB0Max d π σ I e := by
  obtain ⟨s1, s2, -, -, s5⟩ := betaB0F1_sorted hF
  by_cases hex : ∃ kk, X ⊆ betaActiveAfter π kk
  · obtain ⟨kk, hkk⟩ := hex
    have hconv : ∀ a b c : ℕ, a ≤ b → b ≤ c → c < 5 → ∀ r,
        r ∈ (betaB0Act (betaB0Sig d π σ)).getD a [] →
        r ∈ (betaB0Act (betaB0Sig d π σ)).getD c [] →
        r ∈ (betaB0Act (betaB0Sig d π σ)).getD b [] := by
      intro a b c hab hbc hc r h1 h3
      rw [betaB0F1_act_getD d π σ a (by omega), betaB0F1_mem_act] at h1
      rw [betaB0F1_act_getD d π σ c hc, betaB0F1_mem_act] at h3
      rw [betaB0F1_act_getD d π σ b (by omega), betaB0F1_mem_act]
      exact betaB0F1_act_conv π (a := ⟨a, by omega⟩) (b := ⟨b, by omega⟩) (c := ⟨c, hc⟩)
        hab hbc r h1 h3
    have hT : ∀ r ∈ X, r ∈ (betaB0Act (betaB0Sig d π σ)).getD kk.val [] := by
      intro r hr
      rw [betaB0F1_act_getD d π σ kk.val kk.isLt, betaB0F1_mem_act]
      exact hkk hr
    obtain ⟨w, hw, hall⟩ := betaB0F1_wit_exists (betaB0Act (betaB0Sig d π σ)) (by
        simp [betaB0Act]) hconv (d - 2) X (by omega) kk.val kk.isLt hT
    obtain ⟨hwl, hwnd⟩ := betaB0Wit_spec _ _ hw
    have hwc : w.toFinset.card + 2 = d := by
      rw [List.toFinset_card_of_nodup hwnd, hwl]; omega
    have hmem : BetaB0Idx.plane true w 2 ∈ betaB0Idx (betaB0Sig d π σ) := by
      unfold betaB0Idx betaB0Range
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ?_)))
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    have h1 := le_maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) hmem
    have h2 := hFC d π σ I e hF w.toFinset hwc
    have hσ3 : σ.length = 3 := betaB0F1_sigma_len σ hF.plus
    have h3 : betaIdxValR d π σ ((BetaB0Idx.plane true w 2).toIdx σ) I e =
        betaFC d π σ I e w.toFinset := by
      have : (BetaB0Idx.plane true w 2).toIdx σ =
          .plane true w.toFinset σ.toFinset (σ[2]?.getD 0) := by
        simp [BetaB0Idx.toIdx, List.take_of_length_le (show σ.length ≤ 3 by omega)]
      rw [this]; exact h2
    have hbonus : ∑ k, (if X ⊆ betaActiveAfter π k ∧
          1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0) ≤
        ∑ k, (if w.toFinset ⊆ betaActiveAfter π k ∧
          1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hc : X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2
      · rw [if_pos hc]
        have hsub : w.toFinset ⊆ betaActiveAfter π k := by
          intro r hr
          have hall' := hall k.val k.isLt (fun r' hr' => by
            rw [betaB0F1_act_getD d π σ k.val k.isLt, betaB0F1_mem_act]
            exact hc.1 hr') r (by simpa using hr)
          rw [betaB0F1_act_getD d π σ k.val k.isLt, betaB0F1_mem_act] at hall'
          exact hall'
        rw [if_pos ⟨hsub, hc.2⟩]
      · rw [if_neg hc]
        split_ifs
        · exact hF.I_nonneg k
        · exact le_rfl
    have hFCle : betaFC d π σ I e X ≤ betaFC d π σ I e w.toFinset := by
      unfold betaFC
      linarith
    unfold betaB0Max
    linarith
  · simp only [not_exists] at hex
    have hmass : ∑ k, (if X ⊆ betaActiveAfter π k ∧
          1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [if_neg (fun h => hex k h.1)]
    have h := hPure d π σ I e hF hd 1 false
    have hp := betaB0F1_pure_le hF hd hF2 1 false
    simp only [Fin.val_one, Finset.sum_range_one] at h
    simp only [Bool.false_eq_true, if_false, add_zero] at h
    unfold betaFC
    rw [hmass]
    unfold betaEs at s1 s2 s5 h ⊢
    unfold betaB0Max at hp ⊢
    unfold betaK at h ⊢
    try simp only [Nat.cast_ofNat, Nat.cast_one] at h
    try simp only [Nat.cast_ofNat, Nat.cast_one] at ⊢
    linarith

end

end CatalanCore.Uniform.Content.Generic.UR
