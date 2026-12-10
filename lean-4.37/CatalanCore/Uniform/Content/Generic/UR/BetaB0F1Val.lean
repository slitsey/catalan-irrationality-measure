module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowKit
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdRow

/-! # Beta B0, `f1` rows: the explicit value

The value of a row atom is `Σ I_k (((d - |A_k|)_+ + cap_k) - c_k) - r + L₂ + M/2 - (bound part)`
(mean identity and `e₃ = 1/2`).  For `f1 X i m r` every capacity is an explicit natural number in
`d, |X|, z = i + m, r, |A_k|, |X \ A_k|`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The row value in the mean-reduced form. -/
theorem betaB0RowVal_eq {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ)
    (capM : ℕ) :
    betaB0RowVal d π σ I e r capA capL capM =
      (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) + (capA k : ℝ)) - betaCR d π k)) +
        (-(r : ℝ) + (capL 2 : ℝ) + (capM : ℝ) / 2 -
          ((capL 0 : ℝ) * betaEs σ e 0 + ((capL 1 : ℝ) - capL 0) * betaEs σ e 1 +
            ((capL 2 : ℝ) - capL 1) * betaEs σ e 2)) := by
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h3 := hF.e_minus
  unfold betaB0RowVal
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hm]
  simp only [betaEs, h3]
  linarith

/-- Size of the covector set `Y(i, m)`. -/
def betaB0F1z (i : Fin 4) (m : Bool) : ℕ := i.val + (if m then 1 else 0)

def betaB0F1s (d ρ z : ℕ) : ℕ := min ρ d + min z d - min (ρ + z) d

def betaB0F1CapA (d ρ z r a x : ℕ) : ℕ :=
  r + min (betaB0F1s d ρ z) ((min ρ d + min a d - min (a + x) d) + min z d - d) -
    betaB0F1s d ρ z

def betaB0F1CapL (d ρ z r q : ℕ) : ℕ :=
  r + (min ρ d + min q d - min (ρ + q) d) - betaB0F1s d ρ z

def betaB0F1CapM (d ρ z r : ℕ) (m : Bool) : ℕ :=
  r + (if m then min ρ d + min 1 d - min (ρ + 1) d else 0) - betaB0F1s d ρ z

theorem betaB0Ys_card (σ : List (Fin 3)) (hσ : σ ∈ betaPlusOrders) (i : Fin 4) (m : Bool) :
    (betaB0Ys σ i m).card = betaB0F1z i m := by
  have h := betaIdYm_card σ hσ i.val (by omega) m
  have e : betaB0Ys σ i m = betaIdYm σ i.val m := by
    unfold betaB0Ys betaIdYm
    cases m
    · simp
    · ext x; simp
  rw [e, h]; rfl

theorem betaB0_lab_inter (Y Y' : Finset (Fin 4)) :
    betaLab ∅ Y ∩ betaLab ∅ Y' = betaLab ∅ (Y ∩ Y') := by
  ext x
  simp only [betaLab, betaRowLabels, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
    Finset.notMem_empty, false_and, exists_false, false_or]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    cases hab
    exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩

theorem betaB0Ys_inter_card (σ : List (Fin 3)) (hσ : σ ∈ betaPlusOrders) (i : Fin 4) (m : Bool)
    (j : ℕ) (hj : j ≤ 3) : (betaB0Ys σ i m ∩ betaPfx σ j).card = min i.val j := by
  have e : betaB0Ys σ i m ∩ betaPfx σ j = betaPfx σ i.val ∩ betaPfx σ j := by
    unfold betaB0Ys
    cases m
    · simp
    · ext x
      simp only [if_true, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1, h2⟩
        · subst h1
          exact absurd h2 (betaId_three_notMem σ j)
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl h1, h2⟩
  rw [e]
  rcases le_total i.val j with h | h
  · rw [Finset.inter_eq_left.mpr (betaId_pfx_mono σ h), betaPfx_card σ hσ _ (by omega)]
    omega
  · rw [Finset.inter_eq_right.mpr (betaId_pfx_mono σ h), betaPfx_card σ hσ _ (by omega)]
    omega

theorem betaB0F1_meetY (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X : Finset BetaModelRow)
    (Y : Finset (Fin 4)) :
    betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLab ∅ Y) =
      min X.card d + min Y.card d - min (X.card + Y.card) d := by
  rw [betaRowLabels_eq_lab, betaFlatMeet_lab]
  show min (X.card + (∅ : Finset (Fin 4)).card) d + min ((∅ : Finset BetaModelRow).card + Y.card) d -
    min ((X ∪ ∅).card + ((∅ : Finset (Fin 4)) ∪ Y).card) d = _
  simp

theorem betaB0F1_meetRow (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X A : Finset BetaModelRow) :
    betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaRowLabels A) =
      min X.card d + min A.card d - min (A.card + (X \ A).card) d := by
  rw [betaRowLabels_eq_lab X, betaB0_meetRows]
  simp

theorem betaB0F1_val {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (i : Fin 4) (m : Bool)
    (r : ℕ) :
    betaIdxValR d π σ (.f1 X i m r) I e =
      (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i m) r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k)) +
      (-(r : ℝ) +
        ((betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 3) : ℕ) : ℝ) +
        ((betaB0F1CapM d X.card (betaB0F1z i m) r m : ℕ) : ℝ) / 2 -
        (((betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 1) : ℕ) : ℝ) * betaEs σ e 0 +
          (((betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 2) : ℕ) : ℝ) -
            (betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 1) : ℕ)) * betaEs σ e 1 +
          (((betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 3) : ℕ) : ℝ) -
            (betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 2) : ℕ)) * betaEs σ e 2)) := by
  have hσ := hF.plus
  have hY := betaB0_lawY d π σ i m
  have hz := betaB0Ys_card σ hσ i m
  have hs : betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m)) =
      betaB0F1s d X.card (betaB0F1z i m) := by
    rw [hY, betaB0F1_meetY, hz]; rfl
  have hrk : betaUniformRank (betaSig d π σ) (betaLawY (betaSig d π σ) (i, m)) =
      min (betaB0F1z i m) d := by
    rw [hY]
    have := betaB0_rank d π σ ∅ (betaB0Ys σ i m)
    rw [show betaLab ∅ (betaB0Ys σ i m) = betaLab ∅ (betaB0Ys σ i m) from rfl] at this
    rw [this, hz]; simp
  have hL : ∀ j : Fin 3, betaFlatMeet (betaSig d π σ) (betaRowLabels X)
      (betaLawY (betaSig d π σ) (i, m) ∩ betaCovectorPrefix (betaSig d π σ) (j.val + 1)) =
      min X.card d + min (min i.val (j.val + 1)) d - min (X.card + min i.val (j.val + 1)) d := by
    intro j
    rw [hY, betaCovectorPrefix_eq, betaB0_lab_inter]
    have hq : (betaB0Ys σ i m ∩ betaPfx (betaSig d π σ).plusOrder (j.val + 1)).card =
        min i.val (j.val + 1) := betaB0Ys_inter_card σ hσ i m _ (by have := j.isLt; omega)
    rw [betaB0F1_meetY, hq]
  have hM : (if betaMinusLabel ∈ betaLawY (betaSig d π σ) (i, m) then
        betaFlatMeet (betaSig d π σ) (betaRowLabels X) {betaMinusLabel} else 0) =
      (if m then min X.card d + min 1 d - min (X.card + 1) d else 0) := by
    have hmem : betaMinusLabel ∈ betaLawY (betaSig d π σ) (i, m) ↔ m = true := by
      rw [hY]
      unfold betaLab betaB0Ys betaRowLabels betaMinusLabel
      cases m
      · simp [betaId_three_notMem]
      · simp
    by_cases hm : m = true
    · subst hm
      rw [if_pos (hmem.mpr rfl), if_pos rfl, betaMinus_eq, betaB0F1_meetY]
      simp
    · rw [if_neg (fun h => hm (hmem.mp h)), if_neg hm]
  rw [betaB0_f1_val, betaB0RowVal_eq hF]
  have e1 : ∀ k, (r + min (betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m)))
            (betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaRowLabels (betaActiveAfter π k)) +
              betaUniformRank (betaSig d π σ) (betaLawY (betaSig d π σ) (i, m)) - d) -
          betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m))) =
      betaB0F1CapA d X.card (betaB0F1z i m) r (betaActiveAfter π k).card
        (X \ betaActiveAfter π k).card := by
    intro k
    rw [hs, hrk, betaB0F1_meetRow]
    rfl
  have e2 : ∀ j : Fin 3, (r + betaFlatMeet (betaSig d π σ) (betaRowLabels X)
            (betaLawY (betaSig d π σ) (i, m) ∩ betaCovectorPrefix (betaSig d π σ) (j.val + 1)) -
          betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m))) =
      betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val (j.val + 1)) := by
    intro j
    rw [hL, hs]; rfl
  have e3 : (r + (if betaMinusLabel ∈ betaLawY (betaSig d π σ) (i, m) then
            betaFlatMeet (betaSig d π σ) (betaRowLabels X) {betaMinusLabel} else 0) -
          betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m))) =
      betaB0F1CapM d X.card (betaB0F1z i m) r m := by
    rw [hM, hs]; rfl
  simp only [e1, e2, e3]
  rfl

end

end CatalanCore.Uniform.Content.Generic.UR
