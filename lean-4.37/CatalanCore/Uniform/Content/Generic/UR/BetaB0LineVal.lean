module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowKit
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Closed

/-! # Beta B0 lines: the closed value of a combined line atom

For a line `(ε, X, J, j)` at a feasible point, with `n = 2` (`ε = 1`) or `n = 3` (`ε = 0`):
`value = K_n - [ε = 0]/2 - (e₀+e₁+e₂ - e_j) + E[X ⊆ free_k, c_k ≤ n]`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The line index `n = 3 - ε`. -/
def betaLineN (ε : Bool) : ℕ := if ε then 2 else 3

/-- The range bonus `E[X ⊆ free_k, c_k ≤ n]`. -/
def betaLineBonus (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ) (n : ℕ) (X : Finset BetaModelRow) :
    ℝ :=
  ∑ k, if X ⊆ betaModelRows \ betaActiveAfter π k ∧
      (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (n : ℤ) then I k else 0

/-- Pointwise integer identity for the per-fibre term of a line. -/
theorem betaLine_pt (d a : ℕ) (ε : Bool) (P : Prop) [Decidable P] :
    (((d - (a + 4) : ℕ) : ℤ) +
      (if P ∨ min 3 (d - (a + if ε then 0 else 1)) = 3 then 1 else 0) +
      (if a + 4 ≤ d then (if ε then 1 else 0) else 0) - ((if ε then 1 else 0) + 1)) =
    ((d : ℤ) - a - 4) + max ((betaLineN ε : ℤ) - ((d : ℤ) - a)) 0 +
      (if P ∧ (d : ℤ) - a ≤ (betaLineN ε : ℤ) then 1 else 0) := by
  unfold betaLineN
  cases ε <;> by_cases hP : P <;> simp [hP] <;> split_ifs <;> omega

theorem betaLine_val (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) (hF : BetaFeas d π σ I e) (ε : Bool) (X : Finset BetaModelRow)
    (J : Finset (Fin 3)) (j : Fin 3) :
    betaIdxValR d π σ (.line ε X J j) I e =
      betaK d π I (betaLineN ε) - (if ε then 0 else 1 / 2) - (e 0 + e 1 + e 2 - e j.castSucc) +
        betaLineBonus d π I (betaLineN ε) X := by
  unfold betaIdxValR betaIdxAtom betaLawLineAtom
  rw [valR_combAtom]
  simp only [betaSig, betaCombPlusCapacity_eq]
  have hk : ∀ k : Fin 5,
      ((((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) +
        ((if X ⊆ betaModelRows \ betaActiveAfter π k ∨
            min 3 (d - ((betaActiveAfter π k).card + if ε = true then 0 else 1)) = 3
          then 1 else 0 : ℕ) : ℝ) +
        (if (betaActiveAfter π k).card + 4 ≤ d then ((if ε = true then 1 else 0 : ℕ) : ℝ) else 0)) -
        ((1 + if ε = true then 1 else 0 : ℕ) : ℝ)) =
      (((d : ℝ) - (betaActiveAfter π k).card - 4) +
        max ((betaLineN ε : ℝ) - ((d : ℝ) - (betaActiveAfter π k).card)) 0 +
        (if X ⊆ betaModelRows \ betaActiveAfter π k ∧
          (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (betaLineN ε : ℤ) then 1 else 0)) := by
    intro k
    have h := congrArg (Int.cast : ℤ → ℝ)
      (betaLine_pt d (betaActiveAfter π k).card ε (X ⊆ betaModelRows \ betaActiveAfter π k))
    push_cast at h
    push_cast
    linarith
  refine Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => congrArg (fun t => I k * t) (hk k))) ?_
  have hsplit : ∀ k : Fin 5, I k * (((d : ℝ) - (betaActiveAfter π k).card - 4) +
        max ((betaLineN ε : ℝ) - ((d : ℝ) - (betaActiveAfter π k).card)) 0 +
        (if X ⊆ betaModelRows \ betaActiveAfter π k ∧
          (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (betaLineN ε : ℤ) then 1 else 0)) =
      I k * ((d : ℝ) - (betaActiveAfter π k).card) - 4 * I k +
        I k * max ((betaLineN ε : ℝ) - ((d : ℝ) - (betaActiveAfter π k).card)) 0 +
        (if X ⊆ betaModelRows \ betaActiveAfter π k ∧
          (d : ℤ) - ((betaActiveAfter π k).card : ℤ) ≤ (betaLineN ε : ℤ) then I k else 0) := by
    intro k
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ => hsplit k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hF.I_sum]
  have hmean := hF.mean
  have h3 := hF.e_minus
  unfold betaK betaCR betaLineBonus
  simp only [Fin.sum_univ_four]
  fin_cases j <;> cases ε <;> simp [Fin.castSucc] <;> linarith

end

end CatalanCore.Uniform.Content.Generic.UR
