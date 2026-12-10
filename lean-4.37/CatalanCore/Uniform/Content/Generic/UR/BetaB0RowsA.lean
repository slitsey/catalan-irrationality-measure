module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsBase
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsMem

/-! # Beta B0 rows: the pure covector rows and the case `ℓ + i ≥ 3`

`ℓ + i ≥ 3`: the capacities of `f2 X i m` equal those of the pure row `f2 ∅ i m`, the row part
is monotone in `X`, so `f2 X i m ≤ f2 ∅ i m`; the eight pure rows are compared with the retained
`R₀ … R₄` by their affine parts alone.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0_plus_head_last : ∀ σ ∈ betaPlusOrders, σ.head? = some 0 → σ.getLast? ≠ some 0 := by
  decide

theorem betaB0_zero_le_max (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) : 0 ≤ betaB0Max d π σ I e :=
  maxR_nonneg _ _

/-- Compare a pure row with a retained pure row of the same `z`, by the affine parts. -/
theorem betaB0_pure_le_of {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (i : Fin 4) (m : Bool) (i' : Fin 4)
    (m' : Bool) (hz : i.val + betaB0B m < d) (hz' : i'.val + betaB0B m' < d)
    (hb : BetaB0Idx.f2 [] i' m' ∈ betaB0Idx (betaB0Sig d π σ))
    (hρ : i.val + betaB0B m = i'.val + betaB0B m')
    (hκ : betaB0Kap σ e (min i.val 1) (min i.val 2) (min i.val 3) (betaB0B m) ≤
      betaB0Kap σ e (min i'.val 1) (min i'.val 2) (min i'.val 3) (betaB0B m')) :
    betaIdxValR d π σ (.f2 ∅ i m) I e ≤ betaB0Max d π σ I e := by
  have h := betaB0_le_max (I := I) (e := e) hb
  simp only [BetaB0Idx.toIdx, List.toFinset_nil] at h
  refine le_trans ?_ h
  rw [betaB0_pure_val hF hd i m hz, betaB0_pure_val hF hd i' m' hz', hρ]
  linarith

theorem betaB0_pure_le {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (i : Fin 4) (m : Bool)
    (hz : i.val + betaB0B m < d) :
    betaIdxValR d π σ (.f2 ∅ i m) I e ≤ betaB0Max d π σ I e := by
  obtain ⟨huv, hvw, hsum, hu, hw, hvu, hlast, hhead⟩ := betaB0_Es_facts hF
  have h3 := hF.e_minus
  have hσ := hF.plus
  fin_cases i <;> cases m
  · -- (0, false): the full row
    have h := betaB0_le_max (I := I) (e := e) (betaB0_mem_full d π σ)
    simp only [BetaB0Idx.toIdx] at h
    refine le_trans ?_ h
    rw [betaB0_pure_val hF hd _ _ hz, betaB0_full_val hF]
    simp [betaB0B, betaB0Kap]
  · -- (0, true): R₁
    refine betaB0_pure_le_of hF hd _ _ 1 false hz (by simp [betaB0B] at hz ⊢; omega)
      (betaB0_mem_R1 π σ hd) (by simp [betaB0B]) ?_
    simp [betaB0Kap, betaB0B, h3]
    linarith
  · -- (1, false): R₁
    exact betaB0_pure_le_of hF hd _ _ 1 false hz hz (betaB0_mem_R1 π σ hd) rfl le_rfl
  · -- (1, true)
    by_cases hh : σ.head? = some 0
    · have hl : σ.getLast? ≠ some 0 := betaB0_plus_head_last σ hσ hh
      refine betaB0_pure_le_of hF hd _ _ 2 false hz (by simp [betaB0B] at hz ⊢; omega)
        (betaB0_mem_R2a π σ hd hl) (by simp [betaB0B]) ?_
      have := hhead hh
      simp [betaB0Kap, betaB0B, h3]
      linarith
    · exact betaB0_pure_le_of hF hd _ _ 1 true hz hz (betaB0_mem_R2b π σ hd hh) rfl le_rfl
  · -- (2, false)
    by_cases hh : σ.getLast? = some 0
    · refine betaB0_pure_le_of hF hd _ _ 1 true hz (by simp [betaB0B] at hz ⊢; omega)
        (betaB0_mem_R2b π σ hd (fun h => ?_)) (by simp [betaB0B]) ?_
      · have := betaB0_plus_head_last σ hσ h
        exact this hh
      · have := hlast hh
        simp [betaB0Kap, betaB0B, h3]
        linarith
    · exact betaB0_pure_le_of hF hd _ _ 2 false hz hz (betaB0_mem_R2a π σ hd hh) rfl le_rfl
  · -- (2, true): R₃
    exact betaB0_pure_le_of hF hd _ _ 2 true hz hz (betaB0_mem_R3 π σ hd) rfl le_rfl
  · -- (3, false): R₃
    refine betaB0_pure_le_of hF hd _ _ 2 true hz (by simp [betaB0B] at hz ⊢; omega)
      (betaB0_mem_R3 π σ hd) (by simp [betaB0B]) ?_
    simp [betaB0Kap, betaB0B, h3]
    linarith
  · -- (3, true): R₄
    have h5 : 5 ≤ d := by simp [betaB0B] at hz; omega
    exact betaB0_pure_le_of hF hd _ _ 3 true hz hz (betaB0_mem_R4 π σ h5) rfl le_rfl

/-- `ℓ + i ≥ 3`: the row is below the pure row with the same covectors. -/
theorem betaB0_caseA_le {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (m : Bool) (ht : X.card + (i.val + betaB0B m) < d)
    (hl : 3 ≤ (d - (X.card + (i.val + betaB0B m))) + i.val) :
    betaIdxValR d π σ (.f2 X i m) I e ≤ betaIdxValR d π σ (.f2 ∅ i m) I e := by
  rw [betaB0_f2_val_lt hF hd X i m ht, betaB0_f2_val_lt hF hd ∅ i m (by simp; omega)]
  have hi := i.isLt
  simp only [Finset.card_empty, zero_add, Finset.empty_sdiff]
  have c1 : max (min i.val 1) (1 - (d - (X.card + (i.val + betaB0B m)))) =
      max (min i.val 1) (1 - (d - (i.val + betaB0B m))) := by omega
  have c2 : max (min i.val 2) (2 - (d - (X.card + (i.val + betaB0B m)))) =
      max (min i.val 2) (2 - (d - (i.val + betaB0B m))) := by omega
  have c3 : max (min i.val 3) (3 - (d - (X.card + (i.val + betaB0B m)))) =
      max (min i.val 3) (3 - (d - (i.val + betaB0B m))) := by omega
  rw [c1, c2, c3]
  have := betaB0_rho_mono (d := d) (π := π) hF.I_nonneg (i.val + betaB0B m)
    (x := fun k => (X \ betaActiveAfter π k).card) (y := fun _ => 0) (fun k => Nat.zero_le _)
  linarith

theorem betaB0_domA {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (m : Bool) (ht : X.card + (i.val + betaB0B m) < d)
    (hl : 3 ≤ (d - (X.card + (i.val + betaB0B m))) + i.val) :
    betaIdxValR d π σ (.f2 X i m) I e ≤ betaB0Max d π σ I e :=
  le_trans (betaB0_caseA_le hF hd X i m ht hl) (betaB0_pure_le hF hd i m (by omega))

end

end CatalanCore.Uniform.Content.Generic.UR
