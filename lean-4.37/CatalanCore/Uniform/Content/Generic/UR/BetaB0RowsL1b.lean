module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsL1

/-! # Beta B0 rows: the four `ℓ = 1` cases -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- `ℓ = 1, (i, m) = (0, false)`: the value is at most `u - 1/2 ≤ 0`. -/
theorem betaB0_domL1_B {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow)
    (hn : X.card + 1 = d) :
    betaIdxValR d π σ (.f2 X 0 false) I e ≤ betaB0Max d π σ I e := by
  obtain ⟨huv, hvw, hsum, hu, hw, hvu, -, -⟩ := betaB0_Es_facts hF
  have ht : X.card + ((0 : Fin 4).val + betaB0B false) < d := by simp [betaB0B]; omega
  rw [betaB0_f2_val_lt hF hd X 0 false ht]
  have hz : ((0 : Fin 4).val + betaB0B false) = 0 := by simp [betaB0B]
  have hl : d - (X.card + 0) = 1 := by omega
  rw [hz, hl]
  have hρ := betaB0_l1_rho_le (π := π) hF.I_nonneg hF.I_sum X 0 (by omega)
  have h3 := hF.e_minus
  have h0 := betaB0_zero_le_max d π σ I e
  simp [betaB0Kap, betaB0B, h3]
  linarith

/-- The row part at `ℓ = 1` is `≤ 0`, or bounded through the retained `ε = 0` line. -/
theorem betaB0_l1_bound {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (z : ℕ)
    (hn : X.card + z + 1 = d) (p : ℕ) (K : ℕ) (hK : 6 - X.card = K)
    (hmem : ∀ w ∈ betaB0Wit (betaB0FreeL (betaB0Sig d π σ)) K,
      BetaB0Idx.line false w p ∈ betaB0Idx (betaB0Sig d π σ)) :
    betaB0Rho d π I z (fun k => (X \ betaActiveAfter π k).card) ≤ 0 ∨
    betaB0Rho d π I z (fun k => (X \ betaActiveAfter π k).card) + betaEσ σ e p ≤
      betaB0Max d π σ I e + 1 := by
  rcases betaB0_l1_wit hF X z hn with h | ⟨w, hw, hρ⟩
  · left; exact h.le
  · right
    rw [hK] at hw
    have h1 := betaB0_le_max (I := I) (e := e) (hmem w hw)
    simp only [BetaB0Idx.toIdx] at h1
    rw [betaB0_valR_line0] at h1
    unfold betaEσ
    linarith

/-- `ℓ = 1, (i, m) = (0, true)`. -/
theorem betaB0_domL1_C {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow)
    (hn : X.card + 2 = d) :
    betaIdxValR d π σ (.f2 X 0 true) I e ≤ betaB0Max d π σ I e := by
  obtain ⟨huv, hvw, hsum, hu, hw, hvu, -, -⟩ := betaB0_Es_facts hF
  have hd8 := hF.dim.2
  have ht : X.card + ((0 : Fin 4).val + betaB0B true) < d := by simp [betaB0B]; omega
  rw [betaB0_f2_val_lt hF hd X 0 true ht]
  have hz : ((0 : Fin 4).val + betaB0B true) = 1 := by simp [betaB0B]
  have hl : d - (X.card + 1) = 1 := by omega
  rw [hz, hl]
  have hb := betaB0_l1_bound hF X 1 (by omega) 0 (8 - d) (by omega)
    (fun w hw => betaB0_mem_line0_pos0 π σ hd8 hw)
  have h3 := hF.e_minus
  have h0 := betaB0_zero_le_max d π σ I e
  simp [betaB0Kap, betaB0B, h3]
  rcases hb with hb | hb <;> linarith

/-- `ℓ = 1, (i, m) = (1, false)`. -/
theorem betaB0_domL1_D {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow)
    (hn : X.card + 2 = d) :
    betaIdxValR d π σ (.f2 X 1 false) I e ≤ betaB0Max d π σ I e := by
  obtain ⟨huv, hvw, hsum, hu, hw, hvu, -, -⟩ := betaB0_Es_facts hF
  have hd8 := hF.dim.2
  have ht : X.card + ((1 : Fin 4).val + betaB0B false) < d := by simp [betaB0B]; omega
  rw [betaB0_f2_val_lt hF hd X 1 false ht]
  have hz : ((1 : Fin 4).val + betaB0B false) = 1 := by simp [betaB0B]
  have hl : d - (X.card + 1) = 1 := by omega
  rw [hz, hl]
  have hb := betaB0_l1_bound hF X 1 (by omega) 0 (8 - d) (by omega)
    (fun w hw => betaB0_mem_line0_pos0 π σ hd8 hw)
  have h3 := hF.e_minus
  have h0 := betaB0_zero_le_max d π σ I e
  simp [betaB0Kap, betaB0B, h3]
  rcases hb with hb | hb <;> linarith

/-- `ℓ = 1, (i, m) = (1, true)`. -/
theorem betaB0_domL1_E {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow)
    (hn : X.card + 3 = d) :
    betaIdxValR d π σ (.f2 X 1 true) I e ≤ betaB0Max d π σ I e := by
  obtain ⟨huv, hvw, hsum, hu, hw, hvu, -, -⟩ := betaB0_Es_facts hF
  have hd8 := hF.dim.2
  have ht : X.card + ((1 : Fin 4).val + betaB0B true) < d := by simp [betaB0B]; omega
  rw [betaB0_f2_val_lt hF hd X 1 true ht]
  have hz : ((1 : Fin 4).val + betaB0B true) = 2 := by simp [betaB0B]
  have hl : d - (X.card + 2) = 1 := by omega
  rw [hz, hl]
  have hb := betaB0_l1_bound hF X 2 (by omega) 1 (9 - d) (by omega)
    (fun w hw => betaB0_mem_line0_pos1 π σ hd8 hw)
  have h3 := hF.e_minus
  have h0 := betaB0_zero_le_max d π σ I e
  simp [betaB0Kap, betaB0B, h3]
  rcases hb with hb | hb <;> linarith

end

end CatalanCore.Uniform.Content.Generic.UR
