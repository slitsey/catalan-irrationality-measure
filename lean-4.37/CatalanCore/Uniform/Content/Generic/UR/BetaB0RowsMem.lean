module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Family
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Real

/-! # Beta B0 rows: membership of the retained atoms in `betaB0Idx` -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0_le_max {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} {b : BetaB0Idx} (hb : b ∈ betaB0Idx (betaB0Sig d π σ)) :
    betaIdxValR d π σ (b.toIdx σ) I e ≤ betaB0Max d π σ I e :=
  le_maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) hb

theorem betaB0_mem_full (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) :
    BetaB0Idx.full ∈ betaB0Idx (betaB0Sig d π σ) := by
  unfold betaB0Idx; exact List.mem_cons_self

theorem betaB0_mem_R1 {d : ℕ} (π : List (Fin 4)) (σ : List (Fin 3)) (hd : 4 ≤ d) :
    BetaB0Idx.f2 [] 1 false ∈ betaB0Idx (betaB0Sig d π σ) := by
  simp [betaB0Idx, betaB0Pure, betaB0Sig, hd]

theorem betaB0_mem_R2a {d : ℕ} (π : List (Fin 4)) (σ : List (Fin 3)) (hd : 4 ≤ d)
    (h : σ.getLast? ≠ some 0) :
    BetaB0Idx.f2 [] 2 false ∈ betaB0Idx (betaB0Sig d π σ) := by
  simp [betaB0Idx, betaB0Pure, betaB0Sig, hd, h]

theorem betaB0_mem_R2b {d : ℕ} (π : List (Fin 4)) (σ : List (Fin 3)) (hd : 4 ≤ d)
    (h : σ.head? ≠ some 0) :
    BetaB0Idx.f2 [] 1 true ∈ betaB0Idx (betaB0Sig d π σ) := by
  simp [betaB0Idx, betaB0Pure, betaB0Sig, hd, h]

theorem betaB0_mem_R3 {d : ℕ} (π : List (Fin 4)) (σ : List (Fin 3)) (hd : 4 ≤ d) :
    BetaB0Idx.f2 [] 2 true ∈ betaB0Idx (betaB0Sig d π σ) := by
  simp [betaB0Idx, betaB0Pure, betaB0Sig, hd]

theorem betaB0_mem_R4 {d : ℕ} (π : List (Fin 4)) (σ : List (Fin 3)) (hd : 5 ≤ d) :
    BetaB0Idx.f2 [] 3 true ∈ betaB0Idx (betaB0Sig d π σ) := by
  have : 4 ≤ d := by omega
  simp [betaB0Idx, betaB0Pure, betaB0Sig, this, hd]

theorem betaB0_mem_FC {d : ℕ} (π : List (Fin 4)) (σ : List (Fin 3)) {w : List BetaModelRow}
    (hw : w ∈ betaB0Wit (betaB0Act (betaB0Sig d π σ)) (d - 2)) :
    BetaB0Idx.plane true w 2 ∈ betaB0Idx (betaB0Sig d π σ) := by
  unfold betaB0Idx betaB0Range
  simp only [List.mem_cons, List.mem_append, List.mem_map]
  right; right
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨w, hw, rfl⟩)))

theorem betaB0_mem_line0_pos0 {d : ℕ} (π : List (Fin 4)) (σ : List (Fin 3)) (hd : d ≤ 8)
    {w : List BetaModelRow} (hw : w ∈ betaB0Wit (betaB0FreeL (betaB0Sig d π σ)) (8 - d)) :
    BetaB0Idx.line false w 0 ∈ betaB0Idx (betaB0Sig d π σ) := by
  unfold betaB0Idx betaB0Range
  simp only [List.mem_cons, List.mem_append, List.mem_map]
  right; right
  refine Or.inl (Or.inr ?_)
  have hd' : (betaB0Sig d π σ).dimension ≤ 8 := hd
  rw [if_pos hd']
  exact List.mem_map.mpr ⟨w, hw, rfl⟩

theorem betaB0_mem_line0_pos1 {d : ℕ} (π : List (Fin 4)) (σ : List (Fin 3)) (hd : d ≤ 8)
    {w : List BetaModelRow} (hw : w ∈ betaB0Wit (betaB0FreeL (betaB0Sig d π σ)) (9 - d)) :
    BetaB0Idx.line false w 1 ∈ betaB0Idx (betaB0Sig d π σ) := by
  unfold betaB0Idx betaB0Range
  simp only [List.mem_cons, List.mem_append, List.mem_map]
  right; right
  refine Or.inl (Or.inl (Or.inr ?_))
  have hd' : (betaB0Sig d π σ).dimension ≤ 8 := hd
  rw [if_pos hd']
  exact List.mem_map.mpr ⟨w, hw, rfl⟩

end

end CatalanCore.Uniform.Content.Generic.UR
