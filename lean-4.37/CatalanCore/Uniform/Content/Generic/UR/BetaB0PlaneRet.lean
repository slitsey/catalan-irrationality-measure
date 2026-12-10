module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0PlaneVal
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0ActiveRange

/-! # Beta B0 planes: membership of the retained atoms and the cheapest-covector bounds

* membership of the retained pure, fibre and range atoms in `betaB0Idx`;
* `R_1 = K_1 - u ≤ B0max` and `R_2b = K_2 - 1/2 - u ≤ B0max` at every feasible type
  (`d ≥ 4`: the pure rows, by the explicit hypothesis `BetaB0IdPure`; `d ≤ 3`: the combined
  representatives; `d = 2`: `R_2b ≤ 0`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-! ### Retained atoms are below the maximum -/

theorem betaPl_le_max (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) (b : BetaB0Idx) (hb : b ∈ betaB0Idx (betaB0Sig d π σ)) :
    betaIdxValR d π σ (b.toIdx σ) I e ≤ betaB0Max d π σ I e := by
  unfold betaB0Max
  exact le_maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) hb

theorem betaPl_B_nonneg (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) : 0 ≤ betaB0Max d π σ I e := by
  unfold betaB0Max
  exact maxR_nonneg _ _

/-! ### Membership -/

theorem betaPl_mem_pure4 (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (h4 : 4 ≤ d) :
    BetaB0Idx.f2 [] 1 false ∈ betaB0Idx (betaB0Sig d π σ) ∧
    (σ.getLast? ≠ some 0 → BetaB0Idx.f2 [] 2 false ∈ betaB0Idx (betaB0Sig d π σ)) ∧
    (σ.head? ≠ some 0 → BetaB0Idx.f2 [] 1 true ∈ betaB0Idx (betaB0Sig d π σ)) := by
  refine ⟨?_, fun hA => ?_, fun hB => ?_⟩ <;>
    simp [betaB0Idx, betaB0Pure, betaB0Sig, h4, *]

theorem betaPl_mem_pure3 (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (h4 : ¬ 4 ≤ d) :
    BetaB0Idx.plane true (betaB0Rows.take d) 0 ∈ betaB0Idx (betaB0Sig d π σ) ∧
    (σ.head? ≠ some 0 →
      BetaB0Idx.plane false (betaB0Rows.take (d - 1)) 0 ∈ betaB0Idx (betaB0Sig d π σ)) ∧
    (σ.getLast? ≠ some 0 → d = 3 →
      BetaB0Idx.line true (betaB0Rows.take (9 - d)) 2 ∈ betaB0Idx (betaB0Sig d π σ)) := by
  refine ⟨?_, fun hB => ?_, fun hA hd => ?_⟩ <;>
    simp [betaB0Idx, betaB0Pure, betaB0Sig, h4, *]

theorem betaPl_mem_act (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (k : Fin 5) :
    betaB0Active π k ∈ betaB0Act (betaB0Sig d π σ) := by
  fin_cases k <;> simp [betaB0Act, betaB0Sig]

theorem betaPl_mem_FA (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (k : Fin 5)
    (h : (betaB0Active π k).length + 1 = d) :
    BetaB0Idx.plane true (betaB0Active π k) 1 ∈ betaB0Idx (betaB0Sig d π σ) := by
  have hm := betaPl_mem_act d π σ k
  unfold betaB0Idx betaB0Fibre
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inl (Or.inr ⟨_, hm, ?_⟩))
  simp [betaB0Sig, h]

theorem betaPl_mem_DP (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (k : Fin 5)
    (h : (betaB0Active π k).length + 2 = d) (hA : σ.getLast? ≠ some 0) :
    BetaB0Idx.plane false (betaB0Active π k) 1 ∈ betaB0Idx (betaB0Sig d π σ) := by
  have hm := betaPl_mem_act d π σ k
  unfold betaB0Idx betaB0Fibre
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inl (Or.inr ⟨_, hm, ?_⟩))
  simp [betaB0Sig, h, hA]

theorem betaPl_mem_DL (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (k : Fin 5)
    (h : (betaB0Active π k).length + 2 = d) (hB : σ.head? ≠ some 0) :
    BetaB0Idx.line true (betaB0Diff betaB0Rows (betaB0Active π k)) 1 ∈
      betaB0Idx (betaB0Sig d π σ) := by
  have hm := betaPl_mem_act d π σ k
  unfold betaB0Idx betaB0Fibre
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inl (Or.inr ⟨_, hm, ?_⟩))
  simp [betaB0Sig, h, hB]

theorem betaPl_mem_FC (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (w : List BetaModelRow)
    (hw : w ∈ betaB0Wit (betaB0List5 (betaB0Active π)) (d - 2)) :
    BetaB0Idx.plane true w 2 ∈ betaB0Idx (betaB0Sig d π σ) := by
  unfold betaB0Idx betaB0Range
  simp only [List.mem_cons, List.mem_append, List.mem_map]
  refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨w, hw, rfl⟩)))))

theorem betaPl_mem_PC (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (w : List BetaModelRow)
    (h4 : 4 ≤ d) (hw : w ∈ betaB0Wit (betaB0List5 (betaB0Active π)) (d - 3)) :
    BetaB0Idx.plane false w 2 ∈ betaB0Idx (betaB0Sig d π σ) := by
  unfold betaB0Idx betaB0Range
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_ite_nil_right]
  refine Or.inr (Or.inr (Or.inr ⟨h4, w, hw, rfl⟩))

/-! ### Values of retained planes -/

theorem betaPl_valR1 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (A : List BetaModelRow) (m : ℕ) :
    betaIdxValR d π σ ((BetaB0Idx.plane true A m).toIdx σ) I e =
      betaK d π I 1 - betaEs σ e m +
        ∑ k, if A.toFinset ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k then I k else 0 :=
  betaPl_val1 hF _ _ _

theorem betaPl_valR0 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (A : List BetaModelRow) (m : ℕ) :
    betaIdxValR d π σ ((BetaB0Idx.plane false A m).toIdx σ) I e =
      betaK d π I 2 - 1 / 2 - betaEs σ e m +
        ∑ k, if A.toFinset ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k then I k else 0 :=
  betaPl_val0 hF _ _ _

/-- A set of `n` rows has mass zero when it cannot fit. -/
theorem betaPl_card_of {d : ℕ} {π : List (Fin 4)} (X : Finset BetaModelRow) (k : Fin 5)
    (hs : X ⊆ betaActiveAfter π k) (t : ℕ) (hc : (t : ℝ) ≤ betaCR d π k) : X.card + t ≤ d := by
  have h1 := Finset.card_le_card hs
  unfold betaCR at hc
  have : ((t : ℕ) : ℝ) + (betaActiveAfter π k).card ≤ d := by linarith
  have h2 : t + (betaActiveAfter π k).card ≤ d := by exact_mod_cast this
  omega

theorem betaPl_mass0 {d : ℕ} {π : List (Fin 4)} {I : Fin 5 → ℝ} (X : Finset BetaModelRow)
    (t : ℕ) (h : d < X.card + t) :
    (∑ k, if X ⊆ betaActiveAfter π k ∧ t ≤ betaCR d π k then I k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [if_neg]
  rintro ⟨hs, hc⟩
  have := betaPl_card_of X k hs t hc
  omega

theorem betaPl_mass0_1 {d : ℕ} {π : List (Fin 4)} {I : Fin 5 → ℝ} (X : Finset BetaModelRow)
    (h : d < X.card + 1) :
    (∑ k, if X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k then I k else 0) = 0 := by
  have := betaPl_mass0 (π := π) (I := I) X 1 h
  simp only [Nat.cast_one] at this
  exact this

theorem betaPl_mass0_2 {d : ℕ} {π : List (Fin 4)} {I : Fin 5 → ℝ} (X : Finset BetaModelRow)
    (h : d < X.card + 2) :
    (∑ k, if X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k then I k else 0) = 0 := by
  have := betaPl_mass0 (π := π) (I := I) X 2 h
  simp only [Nat.cast_ofNat] at this
  exact this

/-! ### `R_1` -/

theorem betaPl_R1 (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) :
    betaK d π I 1 - betaEs σ e 0 ≤ betaB0Max d π σ I e := by
  by_cases h4 : 4 ≤ d
  · have hm := (betaPl_mem_pure4 d π σ h4).1
    have h := betaPl_le_max d π σ I e _ hm
    have hv := hPure d π σ I e hF h4 1 false
    simp only [BetaB0Idx.toIdx, List.toFinset_nil] at h
    have hv' : betaIdxValR d π σ (.f2 ∅ 1 false) I e = betaK d π I 1 - betaEs σ e 0 := by
      rw [hv]; simp
    rw [hv'] at h
    exact h
  · have hm := (betaPl_mem_pure3 d π σ h4).1
    have h := betaPl_le_max d π σ I e _ hm
    rw [betaPl_valR1 hF] at h
    have hlen : (betaB0Rows.take d).length = d := betaB0_take_length d (by omega)
    have hcard : (betaB0Rows.take d).toFinset.card = d := by
      rw [List.toFinset_card_of_nodup (betaB0_take_nodup d), hlen]
    rw [betaPl_mass0_1 _ (by rw [hcard]; omega)] at h
    simpa using h

/-! ### The line `R_2a` at `d = 3` -/

theorem betaPl_arithLine (d a : ℕ) (hd : d = 3) (P : Prop) [Decidable P] (hP : P ↔ a = 0) :
    ((d - (a + 4) : ℕ) : ℝ) + ((if P ∨ min 3 (d - a) = 3 then 1 else 0 : ℕ) : ℝ) +
      (if a + 4 ≤ d then 1 else 0) - 2 =
    ((d : ℝ) - a) + max (2 - ((d : ℝ) - a)) 0 - 4 := by
  subst hd
  have key : ((3 - (a + 4) : ℕ) : ℤ) + ((if P ∨ min 3 (3 - a) = 3 then 1 else 0 : ℕ) : ℤ) +
      (if a + 4 ≤ 3 then 1 else 0) - 2 =
      ((3 : ℤ) - a) + max (2 - ((3 : ℤ) - a)) 0 - 4 := by
    by_cases hp : P <;> simp [hp] at hP ⊢ <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (2 - ((3 : ℝ) - a)) 0 = (((max (2 - ((3 : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  push_cast at h2 ⊢
  rw [h3] at *
  linarith

theorem betaPl_ptLine3 (d : ℕ) (hd : d = 3) (A : Finset BetaModelRow) :
    betaPtLine1 d betaModelRows A =
      ((d : ℝ) - A.card) + max (2 - ((d : ℝ) - A.card)) 0 - 4 := by
  unfold betaPtLine1
  simp only [betaId_cap_true]
  have hA := betaIdCard_le A
  refine betaPl_arithLine d A.card hd (betaModelRows ⊆ betaModelRows \ A) ?_
  constructor
  · intro h
    have := card_le_card h
    rw [betaId_free_card, betaIdModelRows_card] at this
    omega
  · intro h
    have : A = ∅ := card_eq_zero.mp h
    subst this
    simp

theorem betaPl_valLine3 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : d = 3) (J : Finset (Fin 3)) (j : Fin 3) :
    betaIdxValR d π σ (.line true betaModelRows J j) I e =
      betaK d π I 2 - (e 0 + e 1 + e 2) + e j.castSucc := by
  rw [betaId_valR_line1]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h := betaId_assemble' I (fun k => betaCR d π k) (fun k => max (2 - betaCR d π k) 0)
    (fun k => betaPtLine1 d betaModelRows (betaActiveAfter π k)) (-4) hF.I_sum
    (fun k => by rw [betaPl_ptLine3 d hd]; unfold betaCR; ring)
  rw [h]
  have h3 := hF.e_minus
  unfold betaK
  simp only [Nat.cast_ofNat]
  linarith

theorem betaPl_take6 : (betaB0Rows.take 6).toFinset = betaModelRows := by
  rw [show betaB0Rows.take 6 = betaB0Rows from rfl]
  exact betaB0Rows_toFinset

theorem betaPl_head_last : ∀ σ ∈ betaPlusOrders,
    (σ.head? = some 0 → σ.getLast? ≠ some 0) ∧ (σ.getLast? = some 0 → σ.head? ≠ some 0) := by
  decide

/-! ### `R_2b` -/

theorem betaPl_R2b (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) :
    betaK d π I 2 - 1 / 2 - betaEs σ e 0 ≤ betaB0Max d π σ I e := by
  obtain ⟨hE1, hE2, hE3, hE4, hE5, hE6⟩ := betaPl_eorder hF
  have hd2 := hF.dim.1
  have hsum := betaId_Es_sum hF.plus e
  have hhl := betaPl_head_last σ hF.plus
  by_cases h4 : 4 ≤ d
  · by_cases hh : σ.head? = some 0
    · have hm := (betaPl_mem_pure4 d π σ h4).2.1 (hhl.1 hh)
      have h := betaPl_le_max d π σ I e _ hm
      have hv := hPure d π σ I e hF h4 2 false
      simp only [BetaB0Idx.toIdx, List.toFinset_nil] at h
      have : betaIdxValR d π σ (.f2 ∅ 2 false) I e =
          betaK d π I 2 - (betaEs σ e 0 + betaEs σ e 1) := by
        rw [hv]; simp [Finset.sum_range_succ]
      rw [this] at h
      linarith [hE5 hh]
    · have hm := (betaPl_mem_pure4 d π σ h4).2.2 hh
      have h := betaPl_le_max d π σ I e _ hm
      have hv := hPure d π σ I e hF h4 1 true
      simp only [BetaB0Idx.toIdx, List.toFinset_nil] at h
      have : betaIdxValR d π σ (.f2 ∅ 1 true) I e =
          betaK d π I 2 - betaEs σ e 0 - 1 / 2 := by
        rw [hv]; simp
      rw [this] at h
      linarith
  · by_cases hd3 : d = 3
    · by_cases hh : σ.head? = some 0
      · have hm := (betaPl_mem_pure3 d π σ h4).2.2 (hhl.1 hh) hd3
        have h := betaPl_le_max d π σ I e _ hm
        simp only [BetaB0Idx.toIdx] at h
        have hX : (betaB0Rows.take (9 - d)).toFinset = betaModelRows := by
          subst hd3; exact betaPl_take6
        rw [hX, betaPl_valLine3 hF hd3] at h
        have : e ((σ[2]?.getD 0).castSucc) = betaEs σ e 2 := rfl
        rw [this] at h
        linarith [hE5 hh]
      · have hm := (betaPl_mem_pure3 d π σ h4).2.1 hh
        have h := betaPl_le_max d π σ I e _ hm
        rw [betaPl_valR0 hF] at h
        have hlen : (betaB0Rows.take (d - 1)).length = d - 1 := betaB0_take_length _ (by omega)
        have hcard : (betaB0Rows.take (d - 1)).toFinset.card = d - 1 := by
          rw [List.toFinset_card_of_nodup (betaB0_take_nodup _), hlen]
        rw [betaPl_mass0_2 _ (by rw [hcard]; omega)] at h
        simpa using h
    · have hd : d = 2 := by omega
      have hK := betaPl_K2_d2 hF hd
      have := betaPl_B_nonneg d π σ I e
      linarith

end

end CatalanCore.Uniform.Content.Generic.UR
