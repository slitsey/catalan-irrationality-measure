module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdPt

/-! # Beta B0 Id: the fibre forms `F_A`, `F_B`, `F_C`, `D_P`, `D_L`

Each value is `Σ I_k (c_k + (r - c_k)_+ + indicator - 4)` plus the bound part; the mean identity
`Σ I_k c_k = 7/2 - (e₀+e₁+e₂)` and the sorted-bound permutation identity close it. -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0IdFA : BetaB0IdFA := by
  intro d π σ I e hF X hX
  rw [betaId_valR_plane1]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h := betaId_assemble I (fun k => betaCR d π k)
    (fun k => max (1 - betaCR d π k) 0)
    (fun k => betaPtPlane1 d X (betaActiveAfter π k)) (fun k => betaActiveAfter π k = X) (-4)
    hF.I_sum (fun k => by
      rw [betaId_ptFA d X _ hX]
      simp only [betaCR]; ring)
  rw [h]
  have h3 := hF.e_minus
  unfold betaFA betaK betaFibreMass betaEs betaEσ
  simp only [Nat.cast_one]
  linarith

theorem betaB0IdFC : BetaB0IdFC := by
  intro d π σ I e hF X hX
  rw [betaId_valR_plane1]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h := betaId_assemble I (fun k => betaCR d π k)
    (fun k => max (1 - betaCR d π k) 0)
    (fun k => betaPtPlane1 d X (betaActiveAfter π k))
    (fun k => X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2) (-4)
    hF.I_sum (fun k => by
      rw [betaId_ptFC d X _ hX]
      simp only [betaCR]; rw [sub_eq_add_neg]; congr)
  rw [h]
  have h3 := hF.e_minus
  have hs := betaId_Es_sum hF.plus e
  unfold betaFC betaK betaEs betaEσ at *
  simp only [Nat.cast_one]
  linarith

theorem betaB0IdDP : BetaB0IdDP := by
  intro d π σ I e hF X hX
  rw [betaId_valR_plane0]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h := betaId_assemble I (fun k => betaCR d π k)
    (fun k => max (2 - betaCR d π k) 0)
    (fun k => betaPtPlane0 d X (betaActiveAfter π k)) (fun k => betaActiveAfter π k = X) (-4)
    hF.I_sum (fun k => by
      rw [betaId_ptDP d X _ hX]
      simp only [betaCR]; ring)
  rw [h]
  unfold betaDP betaK betaFibreMass betaEs betaEσ
  simp only [Nat.cast_ofNat]
  linarith

theorem betaB0IdFB : BetaB0IdFB := by
  intro d π σ I e hF X hX
  rw [betaId_valR_line1]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h := betaId_assemble I (fun k => betaCR d π k)
    (fun k => max (2 - betaCR d π k) 0)
    (fun k => betaPtLine1 d X (betaActiveAfter π k))
    (fun k => X ⊆ betaModelRows \ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2) (-4)
    hF.I_sum (fun k => by
      rw [betaId_ptFB d X _ hX]
      simp only [betaCR]; rw [sub_eq_add_neg]; congr)
  rw [h]
  have h3 := hF.e_minus
  have hs := betaId_Es_sum hF.plus e
  unfold betaFB betaK betaEs betaEσ at *
  simp only [Nat.cast_ofNat]
  linarith

theorem betaB0IdDL : BetaB0IdDL := by
  intro d π σ I e hF X hX
  rw [betaId_valR_line1]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h := betaId_assemble I (fun k => betaCR d π k)
    (fun k => max (2 - betaCR d π k) 0)
    (fun k => betaPtLine1 d X (betaActiveAfter π k))
    (fun k => betaActiveAfter π k = betaModelRows \ X) (-4)
    hF.I_sum (fun k => by
      rw [betaId_ptDL d X _ hX]
      simp only [betaCR]; ring)
  rw [h]
  have h3 := hF.e_minus
  have hs := betaId_Es_sum hF.plus e
  unfold betaDL betaK betaFibreMass betaEs betaEσ at *
  simp only [Nat.cast_ofNat]
  linarith

end

end CatalanCore.Uniform.Content.Generic.UR
