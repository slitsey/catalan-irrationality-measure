module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0PlaneRet

/-! # Beta B0 domination: the combined planes (`BetaB0DomPlane`)

A plane atom `.plane ε X J j` with pivot `j` at `σ`-position `q` (and `|J| ≤ q + 1`) has the value
(`BetaB0PlaneVal`)

* `ε = 1`: `K_1 - e_(q) + E[X ⊆ A_i, c_i ≥ 1]`,
* `ε = 0`: `K_2 - 1/2 - e_(q) + E[X ⊆ A_i, c_i ≥ 2]`,

and admission gives `|X| + q + 1 ≥ d + ε`.  The six cases `(ε, q)` are dominated by `R_1`, `R_2b`
(`BetaB0PlaneRet`) or by a retained fibre (`F_A`, `D_P`, `D_L`) or range (`F_C`, the `ε = 0`
plane `j = 3`) atom, the range atoms through the active-range witness `betaB0_active_witness`.

Explicit peer hypotheses: `BetaB0IdPure` (value of the pure rows) and `BetaB0IdDL` (value of `D_L`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaPl_c_nat {d : ℕ} {π : List (Fin 4)} (k : Fin 5) (t : ℕ)
    (hc : (t : ℝ) ≤ betaCR d π k) : (betaActiveAfter π k).card + t ≤ d := by
  unfold betaCR at hc
  have : (t : ℝ) + (betaActiveAfter π k).card ≤ d := by linarith
  have h2 : t + (betaActiveAfter π k).card ≤ d := by exact_mod_cast this
  omega

theorem betaPl_c1 {d : ℕ} {π : List (Fin 4)} (k : Fin 5) (hc : 1 ≤ betaCR d π k) :
    (betaActiveAfter π k).card + 1 ≤ d :=
  betaPl_c_nat k 1 (by exact_mod_cast hc)

theorem betaPl_c2 {d : ℕ} {π : List (Fin 4)} (k : Fin 5) (hc : 2 ≤ betaCR d π k) :
    (betaActiveAfter π k).card + 2 ≤ d :=
  betaPl_c_nat k 2 (by exact_mod_cast hc)

theorem betaPl_pivot : ∀ σ ∈ betaPlusOrders, ∀ (J : Finset (Fin 3)) (j : Fin 3), j ∈ J →
    (∀ k ∈ J, σ.idxOf k ≤ σ.idxOf j) →
      σ[σ.idxOf j]? = some j ∧ σ.idxOf j < 3 ∧ J.card ≤ σ.idxOf j + 1 := by
  decide

/-- The range witness for the active lists of a type. -/
theorem betaPl_range_witness (π : List (Fin 4)) (X : Finset BetaModelRow) (n : ℕ)
    (hn : n ≤ X.card) (k : Fin 5) (hs : X ⊆ betaActiveAfter π k) :
    ∃ w ∈ betaB0Wit (betaB0List5 (betaB0Active π)) n,
      ∀ k', X ⊆ betaActiveAfter π k' → w.toFinset ⊆ betaActiveAfter π k' := by
  obtain ⟨w, hw, hall⟩ := betaB0_active_witness (betaB0Active π) (betaB0_active_cont π) n X hn k
    (fun r hr => by
      have := hs hr
      rwa [← betaB0Active_eq, List.mem_toFinset] at this)
  refine ⟨w, hw, fun k' hk' r hr => ?_⟩
  have h := hall k' (fun r' hr' => by
    have := hk' hr'
    rwa [← betaB0Active_eq, List.mem_toFinset] at this) r (List.mem_toFinset.mp hr)
  rw [← List.mem_toFinset, betaB0Active_eq] at h
  exact h

theorem betaPl_sum_mono {d : ℕ} {π : List (Fin 4)} {I : Fin 5 → ℝ} (hI : ∀ k, 0 ≤ I k)
    (P Q : Fin 5 → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ k, P k → Q k) :
    (∑ k, if P k then I k else 0) ≤ ∑ k, if Q k then I k else 0 := by
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hp : P k
  · rw [if_pos hp, if_pos (h k hp)]
  · rw [if_neg hp]; split_ifs
    · exact hI k
    · exact le_rfl

/-! ### `ε = 1`, pivot at position 1 (`F_A`) -/

theorem betaPl_Q11 (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow)
    (hX : d ≤ X.card + 1) :
    betaK d π I 1 - betaEs σ e 1 +
        (∑ k, if X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k then I k else 0) ≤
      betaB0Max d π σ I e := by
  obtain ⟨hE1, -⟩ := betaPl_eorder hF
  have hR1 := betaPl_R1 hPure hF
  by_cases h : ∃ k, X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k
  · obtain ⟨k, hs, hc⟩ := h
    have h1 := betaPl_c1 (d := d) (π := π) k hc
    have h2 := Finset.card_le_card hs
    have hXe : X = betaActiveAfter π k := Finset.eq_of_subset_of_card_le hs (by omega)
    have hXe' : X = (betaB0Active π k).toFinset := by rw [betaB0Active_eq]; exact hXe
    have hlen : (betaB0Active π k).length + 1 = d := by
      rw [← List.toFinset_card_of_nodup (betaB0Active_nodup π k), betaB0Active_eq]
      have hXc : X.card = (betaActiveAfter π k).card := by rw [hXe]
      omega
    have hm := betaPl_mem_FA d π σ k hlen
    have h := betaPl_le_max d π σ I e _ hm
    rw [betaPl_valR1 hF] at h
    rw [hXe']
    exact h
  · rw [Finset.sum_eq_zero fun k _ => if_neg (fun hh => h ⟨k, hh⟩)]
    linarith

/-! ### `ε = 1`, pivot at position 2 (`F_C`) -/

theorem betaPl_Q12 (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow)
    (hX : d ≤ X.card + 2) :
    betaK d π I 1 - betaEs σ e 2 +
        (∑ k, if X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k then I k else 0) ≤
      betaB0Max d π σ I e := by
  obtain ⟨hE1, hE2, -⟩ := betaPl_eorder hF
  have hR1 := betaPl_R1 hPure hF
  by_cases h : ∃ k, X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k
  · obtain ⟨k, hs, hc⟩ := h
    obtain ⟨w, hw, hall⟩ := betaPl_range_witness π X (d - 2) (by omega) k hs
    have hm := betaPl_mem_FC d π σ w hw
    have h := betaPl_le_max d π σ I e _ hm
    rw [betaPl_valR1 hF] at h
    have hmono := betaPl_sum_mono (d := d) (π := π) hF.I_nonneg
      (fun k => X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k)
      (fun k => w.toFinset ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k)
      (fun k hk => ⟨hall k hk.1, hk.2⟩)
    linarith
  · rw [Finset.sum_eq_zero fun k _ => if_neg (fun hh => h ⟨k, hh⟩)]
    linarith

/-! ### `ε = 0`, pivot at position 2 (the plane `j = 3`), `d ≥ 4` -/

theorem betaPl_Q02 (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow)
    (h4 : 4 ≤ d) (hX : d ≤ X.card + 3) :
    betaK d π I 2 - 1 / 2 - betaEs σ e 2 +
        (∑ k, if X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k then I k else 0) ≤
      betaB0Max d π σ I e := by
  obtain ⟨hE1, hE2, -⟩ := betaPl_eorder hF
  have hR2 := betaPl_R2b hPure hF
  by_cases h : ∃ k, X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k
  · obtain ⟨k, hs, hc⟩ := h
    obtain ⟨w, hw, hall⟩ := betaPl_range_witness π X (d - 3) (by omega) k hs
    have hm := betaPl_mem_PC d π σ w h4 hw
    have h := betaPl_le_max d π σ I e _ hm
    rw [betaPl_valR0 hF] at h
    have hmono := betaPl_sum_mono (d := d) (π := π) hF.I_nonneg
      (fun k => X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k)
      (fun k => w.toFinset ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k)
      (fun k hk => ⟨hall k hk.1, hk.2⟩)
    linarith
  · rw [Finset.sum_eq_zero fun k _ => if_neg (fun hh => h ⟨k, hh⟩)]
    linarith

/-! ### `ε = 0`, pivot at position 1 (`D_P`, `D_L`) -/

theorem betaPl_Q01 (hPure : BetaB0IdPure) (hDL : BetaB0IdDL) {d : ℕ} {π : List (Fin 4)}
    {σ : List (Fin 3)} {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e)
    (X : Finset BetaModelRow) (hX : d ≤ X.card + 2) :
    betaK d π I 2 - 1 / 2 - betaEs σ e 1 +
        (∑ k, if X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k then I k else 0) ≤
      betaB0Max d π σ I e := by
  obtain ⟨hE1, hE2, hE3, hE4, hE5, hE6⟩ := betaPl_eorder hF
  have hR2 := betaPl_R2b hPure hF
  have hhl := betaPl_head_last σ hF.plus
  by_cases h : ∃ k, X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k
  · obtain ⟨k, hs, hc⟩ := h
    have h1 := betaPl_c2 (d := d) (π := π) k hc
    have h2 := Finset.card_le_card hs
    have hXe : X = betaActiveAfter π k := Finset.eq_of_subset_of_card_le hs (by omega)
    have hXe' : X = (betaB0Active π k).toFinset := by rw [betaB0Active_eq]; exact hXe
    have hXc : X.card = (betaActiveAfter π k).card := by rw [hXe]
    have hlen : (betaB0Active π k).length + 2 = d := by
      rw [← List.toFinset_card_of_nodup (betaB0Active_nodup π k), betaB0Active_eq]
      omega
    have hmass : (∑ i, if X ⊆ betaActiveAfter π i ∧ 2 ≤ betaCR d π i then I i else 0) ≤
        ∑ i, if betaActiveAfter π i = X then I i else 0 :=
      betaPl_sum_mono (d := d) (π := π) hF.I_nonneg _ _ (fun i hi => by
        have h3 := betaPl_c2 (d := d) (π := π) i hi.2
        have h4 := Finset.card_le_card hi.1
        exact (Finset.eq_of_subset_of_card_le hi.1 (by omega)).symm)
    by_cases hA : σ.getLast? = some 0
    · -- `0` is σ-last: `D_L` dominates `D_P`
      have hB : σ.head? ≠ some 0 := (hhl.2 hA)
      have hm := betaPl_mem_DL d π σ k hlen hB
      have h := betaPl_le_max d π σ I e _ hm
      have hXd : (betaB0Diff betaB0Rows (betaB0Active π k)).toFinset =
          betaModelRows \ betaActiveAfter π k := by
        rw [betaB0Diff_eq, betaB0Rows_toFinset, betaB0Active_eq]
      have hv := hDL d π σ I e hF (betaB0Diff betaB0Rows (betaB0Active π k)).toFinset (by
        rw [hXd, betaId_free_card]
        have := betaIdCard_le (betaActiveAfter π k)
        omega)
      have hsub : betaActiveAfter π k ⊆ betaModelRows := fun x _ => betaModelRows_mem x
      have hval : betaIdxValR d π σ
          ((BetaB0Idx.line true (betaB0Diff betaB0Rows (betaB0Active π k)) 1).toIdx σ) I e =
            betaDL d π σ I e (betaActiveAfter π k) := by
        show betaIdxValR d π σ (.line true (betaB0Diff betaB0Rows (betaB0Active π k)).toFinset
          (σ.drop 1).toFinset (σ[1]?.getD 0)) I e = _
        rw [hv, hXd, Finset.sdiff_sdiff_eq_self hsub]
      rw [hval] at h
      unfold betaDL betaFibreMass at h
      rw [← hXe] at h
      linarith [hE6 hA]
    · have hm := betaPl_mem_DP d π σ k hlen hA
      have h := betaPl_le_max d π σ I e _ hm
      rw [betaPl_valR0 hF] at h
      rw [hXe']
      exact h
  · rw [Finset.sum_eq_zero fun k _ => if_neg (fun hh => h ⟨k, hh⟩)]
    linarith

/-! ### The theorem -/

theorem betaB0DomPlane_of (hPure : BetaB0IdPure) (hDL : BetaB0IdDL) : BetaB0DomPlane := by
  intro ε X J j d π σ I e hF hadm
  obtain ⟨hjJ, hmax, hcoord⟩ := hadm
  obtain ⟨hpiv, hq3, hJc⟩ := betaPl_pivot σ hF.plus J j hjJ hmax
  have hej : e j.castSucc = betaEs σ e (σ.idxOf j) := by
    unfold betaEs betaEσ; rw [hpiv]; rfl
  change betaCombNegativeCoordinate d ε X.card <
    betaCombNegativeCoordinate d ε (J.card + X.card) at hcoord
  simp only [betaNeg_unfold] at hcoord
  obtain ⟨hE1, hE2, hE3, hE4, hE5, hE6⟩ := betaPl_eorder hF
  have hR1 := betaPl_R1 hPure hF
  have hR2 := betaPl_R2b hPure hF
  generalize hq : σ.idxOf j = q at hej hq3 hJc
  cases ε
  · -- ε = 0
    simp at hcoord
    rw [betaPl_val0 hF, hej]
    interval_cases q
    · rw [betaPl_mass0_2 X (by omega)]
      linarith
    · exact betaPl_Q01 hPure hDL hF X (by omega)
    · by_cases h4 : 4 ≤ d
      · exact betaPl_Q02 hPure hF X h4 (by omega)
      · by_cases hd3 : d = 3
        · have hK := betaPl_K2_K1 d π I
          rw [hF.I_sum] at hK
          have hle := betaPl_sum_mono (d := d) (π := π) hF.I_nonneg
            (fun k => X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k)
            (fun k => 2 ≤ betaCR d π k) (fun k hk => hk.2)
          linarith
        · have := betaPl_Q01 hPure hDL hF X (by have := hF.dim.1; omega)
          linarith
  · -- ε = 1
    simp at hcoord
    rw [betaPl_val1 hF, hej]
    interval_cases q
    · rw [betaPl_mass0_1 X (by omega)]
      linarith
    · exact betaPl_Q11 hPure hF X (by omega)
    · exact betaPl_Q12 hPure hF X (by omega)

end

end CatalanCore.Uniform.Content.Generic.UR
