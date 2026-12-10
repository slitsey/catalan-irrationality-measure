module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Real
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Closed

/-! # Beta B0 domination, calibration spike: the row `f2 X 0 false` (`ℓ = 2`, `j = 0`)

The atom `f2 X 0 false` with `|X| = d - 2` is dominated by `F_C(X)` (paper B0-CORRECTED-THEOREM,
"Only `ℓ = 2, j = 0` remains").  The per-fibre inequality is pointwise in `k`:
`1 - z_k ≤ [c_k ≤ 0] + [X ⊆ A_k, 1 ≤ c_k ≤ 2]`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-! ### Reusable helpers -/

theorem betaSpike_card_union (X A : Finset BetaModelRow) :
    (X ∪ A).card = A.card + (X \ A).card := by
  rw [add_comm]; exact (Finset.card_sdiff_add_card X A).symm

/-- The rank formula for a row set `X` against an active set `A` (uniform matroid of rank `d`). -/
theorem betaSpike_meetRows (d : ℕ) (D : BetaAtomSignature) (hD : D.dimension = d)
    (X A : Finset BetaModelRow) :
    betaFlatMeet D (betaLab X ∅) (betaRowLabels A) =
      min X.card d + min A.card d - min (A.card + (X \ A).card) d := by
  have : betaRowLabels A = betaLab A ∅ := by simp [betaLab]
  rw [this, betaFlatMeet_lab, hD]
  simp [betaSpike_card_union]

/-- The pointwise integer inequality: `1 - z ≤ [c ≤ 0] + [X ⊆ A, 1 ≤ c ≤ 2]`, in the form
`F_C - value` for one fibre (`n = |X|`, `a = |A|`, `x = |X \ A|`). -/
theorem betaSpike_pointwise (n d a x : ℕ) (hn : n + 2 = d) (hx : x ≤ n) (h0 : x = 0 → n ≤ a) :
    0 ≤ max (1 - ((d : ℤ) - a)) 0 +
      (if x = 0 ∧ 1 ≤ (d : ℤ) - a ∧ (d : ℤ) - a ≤ 2 then 1 else 0) -
      (3 - d + (((d - a : ℕ) : ℤ) + ((min n d + min a d - min (a + x) d : ℕ) : ℤ)) -
        ((d : ℤ) - a)) := by
  split_ifs with h <;> omega

/-! ### The spike -/

theorem betaB0_spike_l2j0 :
    ∀ (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ),
      BetaFeas d π σ I e → 4 ≤ d → ∀ X : Finset BetaModelRow, X.card + 2 = d →
        betaIdxValR d π σ (.f2 X 0 false) I e ≤ betaFC d π σ I e X := by
  intro d π σ I e hF hd X hX
  have hD : (betaSig d π σ).dimension = d := rfl
  have hY : betaLawY (betaSig d π σ) (0, false) = ∅ := by simp [betaLawY, betaCovectorPrefix]
  have hU : betaRowLabels X ∪ betaLawY (betaSig d π σ) (0, false) = betaLab X ∅ := by
    rw [hY]; simp [betaLab]
  have hrank : betaUniformRank (betaSig d π σ) (betaLab X ∅) = X.card := by
    simp only [betaUniformRank, betaLab_card, Finset.card_empty, add_zero]
    show min X.card d = X.card
    omega
  have hL : ∀ j : Fin 3, betaFlatMeet (betaSig d π σ) (betaLab X ∅)
      (betaCovectorPrefix (betaSig d π σ) (j.val + 1)) = if j = 2 then 1 else 0 := by
    intro j
    have hc : (betaPfx σ (j.val + 1)).card = min (j.val + 1) 3 :=
      betaPfx_card σ hF.plus _ (by have := j.isLt; omega)
    rw [betaCovectorPrefix_eq, betaFlatMeet_lab]
    show min (X.card + (∅ : Finset (Fin 4)).card) d + min ((∅ : Finset BetaModelRow).card +
      (betaPfx σ (j.val + 1)).card) d - min ((X ∪ ∅).card + ((∅ : Finset (Fin 4)) ∪
      betaPfx σ (j.val + 1)).card) d = _
    simp only [Finset.card_empty, Finset.union_empty, Finset.empty_union, hc]
    fin_cases j <;> simp <;> omega
  have hM : betaFlatMeet (betaSig d π σ) (betaLab X ∅) {betaMinusLabel} = 0 := by
    rw [betaMinus_eq, betaFlatMeet_lab]
    show min (X.card + (∅ : Finset (Fin 4)).card) d + min ((∅ : Finset BetaModelRow).card +
      ({3} : Finset (Fin 4)).card) d - min ((X ∪ ∅).card + ((∅ : Finset (Fin 4)) ∪ {3}).card) d = 0
    simp
    omega
  have hval : betaIdxValR d π σ (.f2 X 0 false) I e =
      (-4 - (X.card : ℝ) + 1) +
        ∑ k, I k * (((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
          ((min X.card d + min (betaActiveAfter π k).card d -
            min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card) d : ℕ) : ℝ)) +
        ((e 0 + e 1 + e 2 + e 3) - betaEσ σ e 2) := by
    unfold betaIdxValR
    simp only [betaIdxAtom, betaLawF2Atom]
    rw [valR_rowAtom]
    simp only [hU, hrank, hL, hM, betaSpike_meetRows d _ hD]
    simp [betaSig]
  -- the per-fibre defect
  have hG : ∀ k, 0 ≤ max (1 - ((d : ℝ) - (betaActiveAfter π k).card)) 0 +
      (if X ⊆ betaActiveAfter π k ∧ 1 ≤ (d : ℝ) - (betaActiveAfter π k).card ∧
          (d : ℝ) - (betaActiveAfter π k).card ≤ 2 then 1 else 0) -
      (3 - d + (((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((min X.card d + min (betaActiveAfter π k).card d -
          min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card) d : ℕ) : ℝ)) -
        ((d : ℝ) - (betaActiveAfter π k).card)) := by
    intro k
    have hx : (X \ betaActiveAfter π k).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
    have h0 : (X \ betaActiveAfter π k).card = 0 → X.card ≤ (betaActiveAfter π k).card := by
      intro h
      exact Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h))
    have h := betaSpike_pointwise X.card d (betaActiveAfter π k).card _ hX hx h0
    have hiff : (X ⊆ betaActiveAfter π k ∧ 1 ≤ (d : ℝ) - (betaActiveAfter π k).card ∧
          (d : ℝ) - (betaActiveAfter π k).card ≤ 2) ↔
        ((X \ betaActiveAfter π k).card = 0 ∧ 1 ≤ (d : ℤ) - (betaActiveAfter π k).card ∧
          (d : ℤ) - (betaActiveAfter π k).card ≤ 2) := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> [skip; skip; skip; skip] <;>
        first | exact_mod_cast h2 | exact_mod_cast h3
    simp only [hiff]
    exact_mod_cast (Int.cast_le (R := ℝ)).2 h
  have hid : ∑ k, I k * (max (1 - ((d : ℝ) - (betaActiveAfter π k).card)) 0 +
      (if X ⊆ betaActiveAfter π k ∧ 1 ≤ (d : ℝ) - (betaActiveAfter π k).card ∧
          (d : ℝ) - (betaActiveAfter π k).card ≤ 2 then 1 else 0) -
      (3 - d + (((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((min X.card d + min (betaActiveAfter π k).card d -
          min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card) d : ℕ) : ℝ)) -
        ((d : ℝ) - (betaActiveAfter π k).card))) =
      (∑ k, I k * max (1 - ((d : ℝ) - (betaActiveAfter π k).card)) 0) +
      (∑ k, if X ⊆ betaActiveAfter π k ∧ 1 ≤ (d : ℝ) - (betaActiveAfter π k).card ∧
          (d : ℝ) - (betaActiveAfter π k).card ≤ 2 then I k else 0) -
      ((3 - d) * ∑ k, I k + ∑ k, I k * (((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((min X.card d + min (betaActiveAfter π k).card d -
          min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card) d : ℕ) : ℝ)) -
        ∑ k, I k * ((d : ℝ) - (betaActiveAfter π k).card)) := by
    have hk : ∀ k, I k * (max (1 - ((d : ℝ) - (betaActiveAfter π k).card)) 0 +
      (if X ⊆ betaActiveAfter π k ∧ 1 ≤ (d : ℝ) - (betaActiveAfter π k).card ∧
          (d : ℝ) - (betaActiveAfter π k).card ≤ 2 then 1 else 0) -
      (3 - d + (((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((min X.card d + min (betaActiveAfter π k).card d -
          min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card) d : ℕ) : ℝ)) -
        ((d : ℝ) - (betaActiveAfter π k).card))) =
      I k * max (1 - ((d : ℝ) - (betaActiveAfter π k).card)) 0 +
      (if X ⊆ betaActiveAfter π k ∧ 1 ≤ (d : ℝ) - (betaActiveAfter π k).card ∧
          (d : ℝ) - (betaActiveAfter π k).card ≤ 2 then I k else 0) -
      ((3 - d) * I k + I k * (((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((min X.card d + min (betaActiveAfter π k).card d -
          min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card) d : ℕ) : ℝ)) -
        I k * ((d : ℝ) - (betaActiveAfter π k).card)) := by
      intro k
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => hk k]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => mul_nonneg (hF.I_nonneg k) (hG k)
  have hmean := hF.mean
  have hsum := hF.I_sum
  unfold betaFC betaK betaCR betaEs
  simp only [Nat.cast_one]
  rw [hval]
  have hXr : (X.card : ℝ) = d - 2 := by
    have : ((X.card + 2 : ℕ) : ℝ) = d := by exact_mod_cast hX
    push_cast at this
    linarith
  have he3 := hF.e_minus
  rw [hid] at hnn
  rw [hsum] at hnn
  linarith

end

end CatalanCore.Uniform.Content.Generic.UR
