module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0LineFacts
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdComb

/-! # Beta B0 lines: the pure remainder

`K_n - [ε = 0]/2 - (u + v) ≤ betaB0Max` for `n = 3 - ε`.  For `d ≥ 4` the dominating atoms are the
pure rows `R_2a, R_2b, R_3` (peer identity `BetaB0IdPure`); for `d = 3` the retained line
`.line true rows 2` or the plane `.plane false (take 2) 0`; for `d = 2` both sides are closed.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- Membership of a retained atom in the B0 value maximum. -/
theorem betaB0_le_max (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) {b : BetaB0Idx} (hb : b ∈ betaB0Idx (betaB0Sig d π σ)) :
    betaIdxValR d π σ (b.toIdx σ) I e ≤ betaB0Max d π σ I e :=
  le_maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) hb

theorem betaB0_zero_le_max (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) : 0 ≤ betaB0Max d π σ I e :=
  maxR_nonneg _ _

theorem betaLine_pt0_ge (d a : ℕ) (P : Prop) [Decidable P] :
    ((d : ℤ) - a) - 4 + max (2 - ((d : ℤ) - a)) 0 ≤
      ((d - (a + 4) : ℕ) : ℤ) +
        ((if P ∨ min 3 (d - (a + 1)) = 0 then min 3 (d - (a + 1)) else min 3 (d - (a + 1)) - 1 : ℕ) : ℤ)
        - 2 := by
  by_cases hp : P <;> simp [hp] <;> omega

/-- Every `ε = 0` plane is at least `K_2 - 1/2 - e_j`. -/
theorem betaLine_plane0_lb {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (J : Finset (Fin 3))
    (j : Fin 3) :
    betaK d π I 2 - 1 / 2 - e j.castSucc ≤ betaIdxValR d π σ (.plane false X J j) I e := by
  rw [betaId_valR_plane0]
  have hk : ∀ k : Fin 5, ((d : ℝ) - (betaActiveAfter π k).card) - 4 +
      max (2 - ((d : ℝ) - (betaActiveAfter π k).card)) 0 ≤
        betaPtPlane0 d X (betaActiveAfter π k) := by
    intro k
    have h := betaLine_pt0_ge d (betaActiveAfter π k).card (X ⊆ betaActiveAfter π k)
    have h2 := Int.cast_le (R := ℝ) |>.2 h
    unfold betaPtPlane0
    rw [betaCombPlusCapacity_eq]
    push_cast at h2 ⊢
    simpa using h2
  have hmean := hF.mean
  have hsum := hF.I_sum
  have hs : ∑ k, I k * (((d : ℝ) - (betaActiveAfter π k).card) - 4 +
      max (2 - ((d : ℝ) - (betaActiveAfter π k).card)) 0) ≤
      ∑ k, I k * betaPtPlane0 d X (betaActiveAfter π k) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) (hF.I_nonneg k)
  have hexp : ∑ k, I k * (((d : ℝ) - (betaActiveAfter π k).card) - 4 +
      max (2 - ((d : ℝ) - (betaActiveAfter π k).card)) 0) =
      (7 / 2 - (e 0 + e 1 + e 2)) - 4 + betaK d π I 2 := by
    have hk2 : ∀ k : Fin 5, I k * (((d : ℝ) - (betaActiveAfter π k).card) - 4 +
        max (2 - ((d : ℝ) - (betaActiveAfter π k).card)) 0) =
        I k * ((d : ℝ) - (betaActiveAfter π k).card) - 4 * I k +
          I k * max (2 - ((d : ℝ) - (betaActiveAfter π k).card)) 0 := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => hk2 k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, hmean]
    simp only [betaK, betaCR, Nat.cast_ofNat]
    ring
  have : e 0 + e 1 + e 2 - e j.castSucc ≥ 0 - e j.castSucc + (e 0 + e 1 + e 2) := by linarith
  linarith

theorem betaLine_f2_val (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (h4 : 4 ≤ d) (p : Fin 4)
    (m' : Bool) :
    betaIdxValR d π σ ((BetaB0Idx.f2 [] p m').toIdx σ) I e =
      betaK d π I (p.val + (if m' then 1 else 0)) - (∑ i ∈ Finset.range p.val, betaEs σ e i) -
        (if m' then 1 / 2 else 0) := by
  have := hPure d π σ I e hF h4 p m'
  rw [← this]
  rfl

theorem betaLine_last_head : ∀ σ ∈ betaPlusOrders, σ.getLast? = some 0 → σ.head? ≠ some 0 := by
  decide

theorem betaLine_pure (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (ε : Bool) :
    betaK d π I (betaLineN ε) - (if ε then 0 else 1 / 2) -
        (betaEσ σ e 0 + betaEσ σ e 1) ≤ betaB0Max d π σ I e := by
  obtain ⟨hu, hv, hS, -, -, -, hlast, -⟩ := betaB0_Es_facts hF
  obtain ⟨hw1, -⟩ := betaLine_es_extra hF
  obtain ⟨hd2, hd8⟩ := hF.dim
  have hz := betaB0_zero_le_max d π σ I e
  by_cases h4 : 4 ≤ d
  · cases ε
    · have hm : BetaB0Idx.f2 [] 2 true ∈ betaB0Idx (betaB0Sig d π σ) := by
        simp [betaB0Idx, betaB0Pure, betaB0Sig, h4]
      have h1 := betaB0_le_max d π σ I e hm
      rw [betaLine_f2_val hPure hF h4] at h1
      simp [Finset.sum_range_succ, betaEs, betaLineN] at h1 ⊢
      linarith
    · by_cases hA : σ.getLast? ≠ some 0
      · have hm : BetaB0Idx.f2 [] 2 false ∈ betaB0Idx (betaB0Sig d π σ) := by
          simp [betaB0Idx, betaB0Pure, betaB0Sig, h4, hA]
        have h1 := betaB0_le_max d π σ I e hm
        rw [betaLine_f2_val hPure hF h4] at h1
        simp [Finset.sum_range_succ, betaEs, betaLineN] at h1 ⊢
        linarith
      · have hA' : σ.getLast? = some 0 := not_not.mp hA
        have hB := betaLine_last_head σ hF.plus hA'
        have hm : BetaB0Idx.f2 [] 1 true ∈ betaB0Idx (betaB0Sig d π σ) := by
          simp [betaB0Idx, betaB0Pure, betaB0Sig, h4, hB]
        have h1 := betaB0_le_max d π σ I e hm
        rw [betaLine_f2_val hPure hF h4] at h1
        have h2 := hlast hA'
        simp [Finset.sum_range_succ, betaEs, betaLineN] at h1 ⊢
        linarith
  · have hd : d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl
    · cases ε
      · rw [betaK_closed hF (betaLineN false) (by simp [betaLineN])]
        simp only [betaLineN, Bool.false_eq_true, ite_false, Nat.cast_ofNat]
        linarith
      · rw [betaK_closed hF (betaLineN true) (by simp [betaLineN])]
        simp only [betaLineN, ite_true, Nat.cast_ofNat]
        linarith
    · cases ε
      · rw [betaK_closed hF (betaLineN false) (by simp [betaLineN])]
        simp only [betaLineN, Bool.false_eq_true, ite_false, Nat.cast_ofNat]
        linarith
      · by_cases hA : σ.getLast? ≠ some 0
        · have hm : BetaB0Idx.line true (betaB0Rows.take 6) 2 ∈ betaB0Idx (betaB0Sig 3 π σ) := by
            simp [betaB0Idx, betaB0Pure, betaB0Sig, hA]
          have h1 := betaB0_le_max 3 π σ I e hm
          have h2 : betaIdxValR 3 π σ ((BetaB0Idx.line true (betaB0Rows.take 6) 2).toIdx σ) I e =
              _ := betaLine_val 3 π σ I e hF true _ _ _
          have h3 := betaLineBonus_nonneg 3 π I hF.I_nonneg (betaLineN true) (betaB0Rows.take 6).toFinset
          rw [h2] at h1
          simp only [betaLineN, ite_true, betaEσ] at h1 h3 ⊢
          have h4' : betaEσ σ e 2 = e ((σ[2]?.getD 0).castSucc) := rfl
          unfold betaEσ at hS hu hv
          linarith
        · have hA' : σ.getLast? = some 0 := not_not.mp hA
          have hB := betaLine_last_head σ hF.plus hA'
          have hm : BetaB0Idx.plane false (betaB0Rows.take 2) 0 ∈
              betaB0Idx (betaB0Sig 3 π σ) := by
            simp [betaB0Idx, betaB0Pure, betaB0Sig, hB]
          have h1 := betaB0_le_max 3 π σ I e hm
          have h2 := betaLine_plane0_lb hF (betaB0Rows.take 2).toFinset (σ.take 1).toFinset
            (σ[0]?.getD 0)
          have h3 := hlast hA'
          simp only [BetaB0Idx.toIdx] at h1
          simp only [betaLineN, ite_true, Bool.false_eq_true, ite_false] at h1 h2 ⊢
          have h4' : betaEσ σ e 0 = e ((σ[0]?.getD 0).castSucc) := rfl
          linarith

end

end CatalanCore.Uniform.Content.Generic.UR
