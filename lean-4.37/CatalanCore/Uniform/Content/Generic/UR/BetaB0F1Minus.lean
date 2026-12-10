module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Cases

/-! # Beta B0, `f1` rows with `|X| < d`: `r = 0` and the minus label

* `r = 0`: the value is `K₀ = R₀`, the pure row `f2 ∅ 0 false`.
* `m = true`: the atom `(X, i, true, r + 1)` is below `(X, i, false, r)` (the minus costs one).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0F1_admit_s {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    (hσ : σ ∈ betaPlusOrders) (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) :
    betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m)) =
      betaB0F1s d X.card (betaB0F1z i m) := by
  rw [betaB0_lawY, betaB0F1_meetY, betaB0Ys_card σ hσ i m]; rfl

/-- `r = 0` with `|X| < d`. -/
theorem betaB0F1_zero (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d)
    (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) (hρ : X.card < d) :
    betaIdxValR d π σ (.f1 X i m 0) I e ≤ betaIdxValR d π σ (.f2 ∅ 0 false) I e := by
  have hz := betaB0F1_z_le i m
  have hi := i.isLt
  have hzz : (i : ℕ) ≤ betaB0F1z i m := by unfold betaB0F1z; cases m <;> simp
  rw [betaB0F1_val_known hF X i m 0 0 0 0
    (by unfold betaB0F1CapL betaB0F1s; omega) (by unfold betaB0F1CapL betaB0F1s; omega)
    (by unfold betaB0F1CapL betaB0F1s; omega)
    (by unfold betaB0F1CapM betaB0F1s; cases m <;> simp <;> omega)]
  have h := hPure d π σ I e hF hd 0 false
  simp only [Fin.val_zero, Finset.range_zero, Finset.sum_empty, Bool.false_eq_true, if_false,
    add_zero, sub_zero, Nat.cast_zero] at h
  rw [h]
  have hs : (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i m) 0 (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k)) ≤ betaK d π I 0 := by
    unfold betaK
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hF.I_nonneg k)
    have h2 := (Int.cast_le (R := ℝ)).2 (betaB0F1_pt0 d X.card (betaActiveAfter π k).card
      (X \ betaActiveAfter π k).card (betaB0F1z i m) hd hz (betaB0F1_card_le X _))
    push_cast at h2
    unfold betaCR
    simpa using h2
  simp only [Nat.cast_zero] at hs ⊢
  linarith

/-- The minus label costs one. -/
theorem betaB0F1_minus_le {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (r : ℕ) (hρ : X.card < d) (hrs : r + 1 ≤ betaB0F1s d X.card (betaB0F1z i true)) :
    betaIdxValR d π σ (.f1 X i true (r + 1)) I e ≤ betaIdxValR d π σ (.f1 X i false r) I e := by
  have hi := i.isLt
  have hzt : betaB0F1z i true = betaB0F1z i false + 1 := by simp [betaB0F1z]
  have hzf : betaB0F1z i false = i.val := by simp [betaB0F1z]
  rw [hzt, hzf] at hrs
  have hrs0 := hrs
  unfold betaB0F1s at hrs0
  rw [betaB0F1_val hF X i true (r + 1), betaB0F1_val hF X i false r, hzt]
  have hL : ∀ q : ℕ, q ≤ 3 → betaB0F1CapL d X.card (betaB0F1z i false + 1) (r + 1) q =
      betaB0F1CapL d X.card (betaB0F1z i false) r q := by
    intro q hq
    unfold betaB0F1CapL betaB0F1s
    rw [hzf]
    omega
  have hMt : betaB0F1CapM d X.card (betaB0F1z i false + 1) (r + 1) true = 0 := by
    unfold betaB0F1CapM betaB0F1s
    rw [hzf]
    simp only [if_true]
    omega
  have hMf : betaB0F1CapM d X.card (betaB0F1z i false) r false = 0 := by
    unfold betaB0F1CapM betaB0F1s
    rw [hzf]
    simp only [Bool.false_eq_true, if_false]
    omega
  rw [hL _ (by omega), hL _ (by omega), hL _ (by omega), hMt, hMf]
  have hsum : (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i false + 1) (r + 1) (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k)) ≤
      (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i false) r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k)) + 1 := by
    have h1 : ∀ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i false + 1) (r + 1) (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k) ≤
        I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i false) r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k) + I k := by
      intro k
      obtain ⟨hxa, hxr⟩ := betaB0F1_fibre_facts X (betaActiveAfter π k)
      have h := betaB0F1_ptMinus d X.card (betaActiveAfter π k).card (X \ betaActiveAfter π k).card
        (betaB0F1z i false) (r + 1) hd (by rw [hzf]; omega) hρ (by omega) hrs hxa hxr
      simp only [Nat.add_sub_cancel] at h
      have h' : ((betaB0F1CapA d X.card (betaB0F1z i false + 1) (r + 1) (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ) ≤
          ((betaB0F1CapA d X.card (betaB0F1z i false) r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ) + 1 := by exact_mod_cast h
      have := hF.I_nonneg k
      nlinarith
    calc _ ≤ ∑ k, (I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i false) r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k) + I k) :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = _ := by rw [Finset.sum_add_distrib, hF.I_sum]
  push_cast
  linarith

end

end CatalanCore.Uniform.Content.Generic.UR
