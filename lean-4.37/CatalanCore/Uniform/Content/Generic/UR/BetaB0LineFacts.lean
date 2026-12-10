module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0LineVal
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsFacts
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdBase

/-! # Beta B0 lines: bonus bounds, plus-bound order facts, closed `K_n` for `n ≥ d`

* the range bonus `E[X ⊆ free_k, c_k ≤ n]` is nonnegative, monotone in the free-set inclusion,
  vanishes when `|X| + d ≥ 7 + n`, and is at most the exact-fibre mass of `rows \ X` when
  `|X| + d ≥ 6 + n`;
* `u + 1/2·[…]` facts on the sorted plus bounds;
* `K_n = n - 7/2 + (e₀+e₁+e₂)` for `d ≤ n`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-! ### The bonus -/

theorem betaLineBonus_nonneg (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ) (hI : ∀ k, 0 ≤ I k)
    (n : ℕ) (X : Finset BetaModelRow) : 0 ≤ betaLineBonus d π I n X :=
  Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hI k]

theorem betaLineBonus_mono (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ) (hI : ∀ k, 0 ≤ I k)
    (n : ℕ) (X W : Finset BetaModelRow)
    (h : ∀ k : Fin 5, X ⊆ betaModelRows \ betaActiveAfter π k →
      W ⊆ betaModelRows \ betaActiveAfter π k) :
    betaLineBonus d π I n X ≤ betaLineBonus d π I n W := by
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h1 : X ⊆ betaModelRows \ betaActiveAfter π k ∧
      (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (n : ℤ)
  · have h2 : W ⊆ betaModelRows \ betaActiveAfter π k ∧
        (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (n : ℤ) := ⟨h k h1.1, h1.2⟩
    simp [h1, h2]
  · rw [if_neg h1]
    split_ifs
    · exact hI k
    · exact le_refl _

theorem betaLine_card_disjoint (X A : Finset BetaModelRow) (h : X ⊆ betaModelRows \ A) :
    X.card + A.card ≤ 6 := by
  have h1 := Finset.card_le_card h
  rw [betaModelRows_compl_card] at h1
  have h2 := betaIdCard_le A
  omega

/-- A fibre met by `X` with `|X| + d ≥ 6 + n` and `c ≤ n` is exactly `rows \ X`. -/
theorem betaLine_fibre_eq (d n : ℕ) (X A : Finset BetaModelRow) (hx : 6 + n ≤ X.card + d)
    (hXA : X ⊆ betaModelRows \ A) (hc : (d : ℤ) - (A.card : ℤ) ≤ (n : ℤ)) :
    A = betaModelRows \ X := by
  have h1 := betaLine_card_disjoint X A hXA
  have hc' : d ≤ A.card + n := by omega
  have hcard : (betaModelRows \ A).card = X.card := by
    rw [betaModelRows_compl_card]; omega
  have heq : X = betaModelRows \ A :=
    Finset.eq_of_subset_of_card_le hXA (by rw [hcard])
  ext x
  have hxr : x ∈ betaModelRows := betaModelRows_mem x
  rw [heq]
  simp [hxr]

theorem betaLineBonus_le_fibre (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ) (hI : ∀ k, 0 ≤ I k)
    (n : ℕ) (X : Finset BetaModelRow) (hx : 6 + n ≤ X.card + d) :
    betaLineBonus d π I n X ≤ betaFibreMass π I (fun A => A = betaModelRows \ X) := by
  unfold betaLineBonus betaFibreMass
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h1 : X ⊆ betaModelRows \ betaActiveAfter π k ∧
      (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (n : ℤ)
  · have := betaLine_fibre_eq d n X _ hx h1.1 h1.2
    rw [if_pos h1, if_pos this]
  · rw [if_neg h1]
    split_ifs
    · exact hI k
    · exact le_refl _

theorem betaLineBonus_zero (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ)
    (n : ℕ) (X : Finset BetaModelRow) (hx : 7 + n ≤ X.card + d) :
    betaLineBonus d π I n X = 0 := by
  unfold betaLineBonus
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have := betaLine_card_disjoint X _ h1
  omega

theorem betaLineBonus_zero_of_none (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ)
    (n : ℕ) (X : Finset BetaModelRow)
    (h : ∀ k : Fin 5, ¬ (X ⊆ betaModelRows \ betaActiveAfter π k ∧
      (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (n : ℤ))) :
    betaLineBonus d π I n X = 0 := by
  unfold betaLineBonus
  exact Finset.sum_eq_zero fun k _ => by rw [if_neg (h k)]

/-! ### The plus bounds -/

theorem betaLine_es_extra {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) :
    betaEσ σ e 2 ≤ 1 ∧
      (σ.head? = some 0 → betaEσ σ e 1 + 1 / 2 ≤ betaEσ σ e 0 + betaEσ σ e 2) := by
  have hσ := hF.plus
  have hs := hF.sorted
  have hp := hF.e_pair
  have hz := hF.e_zero
  simp only [betaPlusOrders, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [betaEσ, and_assoc, ← le_iff_lt_or_eq] at hs ⊢ <;>
    rcases hs with ⟨h1, h2, h3⟩ <;>
    rcases hp with ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩ <;>
    (repeat' apply And.intro) <;> intros <;> linarith

/-- The pivot of the plus order: `σ[σ.idxOf j] = j`, and the support bound `|J| + idxOf j ≤ 3`. -/
theorem betaLine_pivot : ∀ σ ∈ betaPlusOrders, ∀ (J : Finset (Fin 3)) (j : Fin 3), j ∈ J →
    (∀ k ∈ J, σ.idxOf j ≤ σ.idxOf k) →
      σ.idxOf j < 3 ∧ σ[σ.idxOf j]?.getD 0 = j ∧ J.card + σ.idxOf j ≤ 3 := by
  decide

/-- `K_n` in closed form when `d ≤ n`. -/
theorem betaK_closed {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (n : ℕ) (hn : d ≤ n) :
    betaK d π I n = n - 7 / 2 + (e 0 + e 1 + e 2) := by
  have hmean := hF.mean
  have hsum := hF.I_sum
  have hk : ∀ k : Fin 5, I k * max ((n : ℝ) - betaCR d π k) 0 =
      I k * (n : ℝ) - I k * ((d : ℝ) - ((betaActiveAfter π k).card : ℝ)) := by
    intro k
    have h1 : ((betaActiveAfter π k).card : ℝ) ≥ 0 := Nat.cast_nonneg _
    have h2 : (d : ℝ) ≤ n := by exact_mod_cast hn
    have : max ((n : ℝ) - betaCR d π k) 0 = (n : ℝ) - ((d : ℝ) - (betaActiveAfter π k).card) := by
      unfold betaCR
      exact max_eq_left (by linarith)
    rw [this]; ring
  unfold betaK
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hmean]
  ring

end

end CatalanCore.Uniform.Content.Generic.UR
