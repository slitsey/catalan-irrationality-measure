module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowKit

/-! # Beta B0 rows: the real value of the `ε = 0` line -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The fibre term of the `ε = 0` line: `(c - 4)_+ + [X ⊆ free ∨ c ≥ 4] - 1`. -/
def betaB0PtLine0 (d : ℕ) (X A : Finset BetaModelRow) : ℝ :=
  ((d - (A.card + 4) : ℕ) : ℝ) +
    ((if X ⊆ betaModelRows \ A ∨ min 3 (d - (A.card + 1)) = 3 then 1 else 0 : ℕ) : ℝ) - 1

theorem betaB0_valR_line0 (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X : Finset BetaModelRow)
    (J : Finset (Fin 3)) (j : Fin 3) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) :
    betaIdxValR d π σ (.line false X J j) I e =
      (∑ k, I k * betaB0PtLine0 d X (betaActiveAfter π k)) + e j.castSucc := by
  unfold betaIdxValR betaIdxAtom betaLawLineAtom
  rw [valR_combAtom]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hc : betaCombPlusCapacity d false (betaActiveAfter π k) =
        min 3 (d - ((betaActiveAfter π k).card + 1)) := by
      rw [betaCombPlusCapacity_eq]; simp
    simp [betaB0PtLine0, betaSig, Nat.cast_ite, hc]
  · simp only [Fin.sum_univ_four]
    fin_cases j <;> simp

end

end CatalanCore.Uniform.Content.Generic.UR
