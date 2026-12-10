module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdBase

/-! # Beta B0 Id: the clean real value of the combined line and plane atoms -/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The fibre term of the `ε = 1` line. -/
def betaPtLine1 (d : ℕ) (X A : Finset BetaModelRow) : ℝ :=
  ((d - (A.card + 4) : ℕ) : ℝ) +
    ((if X ⊆ betaModelRows \ A ∨ betaCombPlusCapacity d true A = 3 then 1 else 0 : ℕ) : ℝ) +
    (if A.card + 4 ≤ d then 1 else 0) - 2

/-- The fibre term of the `ε = 1` plane. -/
def betaPtPlane1 (d : ℕ) (X A : Finset BetaModelRow) : ℝ :=
  ((d - (A.card + 4) : ℕ) : ℝ) +
    ((if X ⊆ A ∨ betaCombPlusCapacity d true A = 0 then betaCombPlusCapacity d true A
      else betaCombPlusCapacity d true A - 1 : ℕ) : ℝ) +
    (if A.card + 4 ≤ d then 1 else 0) - 3

/-- The fibre term of the `ε = 0` plane. -/
def betaPtPlane0 (d : ℕ) (X A : Finset BetaModelRow) : ℝ :=
  ((d - (A.card + 4) : ℕ) : ℝ) +
    ((if X ⊆ A ∨ betaCombPlusCapacity d false A = 0 then betaCombPlusCapacity d false A
      else betaCombPlusCapacity d false A - 1 : ℕ) : ℝ) - 2

theorem betaId_valR_line1 (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X : Finset BetaModelRow)
    (J : Finset (Fin 3)) (j : Fin 3) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) :
    betaIdxValR d π σ (.line true X J j) I e =
      (∑ k, I k * betaPtLine1 d X (betaActiveAfter π k)) + (e j.castSucc + e 3) := by
  unfold betaIdxValR betaIdxAtom betaLawLineAtom
  rw [valR_combAtom]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [betaPtLine1, betaSig, Nat.cast_ite]
    split_ifs <;> simp_all
  · simp only [Fin.sum_univ_four]
    fin_cases j <;> simp

theorem betaId_valR_plane1 (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X : Finset BetaModelRow)
    (J : Finset (Fin 3)) (j : Fin 3) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) :
    betaIdxValR d π σ (.plane true X J j) I e =
      (∑ k, I k * betaPtPlane1 d X (betaActiveAfter π k)) + (e 0 + e 1 + e 2 - e j.castSucc + e 3) := by
  unfold betaIdxValR betaIdxAtom betaLawPlaneAtom
  rw [valR_combAtom]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [betaPtPlane1, betaSig, Nat.cast_ite]
    split_ifs <;> simp_all
  · simp only [Fin.sum_univ_four]
    fin_cases j <;> simp [betaLawCombFullWeights] <;> ring

theorem betaId_valR_plane0 (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X : Finset BetaModelRow)
    (J : Finset (Fin 3)) (j : Fin 3) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) :
    betaIdxValR d π σ (.plane false X J j) I e =
      (∑ k, I k * betaPtPlane0 d X (betaActiveAfter π k)) + (e 0 + e 1 + e 2 - e j.castSucc) := by
  unfold betaIdxValR betaIdxAtom betaLawPlaneAtom
  rw [valR_combAtom]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [betaPtPlane0, betaSig, Nat.cast_ite]
    split_ifs <;> simp_all
  · simp only [Fin.sum_univ_four]
    fin_cases j <;> simp [betaLawCombFullWeights] <;> ring

end

end CatalanCore.Uniform.Content.Generic.UR
