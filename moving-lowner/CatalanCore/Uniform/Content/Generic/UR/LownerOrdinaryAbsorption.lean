module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset

/-- After moving the chosen row to the front, this is the joint pivot's residual block. -/
def lownerOrdinarySchur {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    Matrix (Fin m) (Fin n) ℚ :=
  fun i j => A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ

def lownerOrdinarySchurRhs {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ)
    (V : Fin (m + 1) → ℚ) : Fin m → ℚ :=
  fun i => V i.succ - (A i.succ 0 / A 0 0) * V 0

def lownerOrdinaryPivotTail {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ)
    (x : Fin n → ℚ) : ℚ :=
  ∑ j, A 0 j.succ * x j

private theorem lownerOrdinary_mulVec_head {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (x : Fin (n + 1) → ℚ) :
    (A *ᵥ x) 0 = A 0 0 * x 0 + lownerOrdinaryPivotTail A (Fin.tail x) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lownerOrdinaryPivotTail, Fin.tail]

private theorem lownerOrdinary_mulVec_schur {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (hp : A 0 0 ≠ 0)
    (x : Fin (n + 1) → ℚ) (i : Fin m) :
    (lownerOrdinarySchur A *ᵥ Fin.tail x) i =
      (A *ᵥ x) i.succ - (A i.succ 0 / A 0 0) * (A *ᵥ x) 0 := by
  rw [lownerOrdinary_mulVec_head]
  have hSum :
      (∑ j : Fin n, ((A i.succ 0 / A 0 0) * A 0 j.succ) * x j.succ) =
        (A i.succ 0 / A 0 0) * lownerOrdinaryPivotTail A (Fin.tail x) := by
    rw [lownerOrdinaryPivotTail, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (A i.succ 0 / A 0 0 * A 0 j.succ) * x j.succ =
      (A i.succ 0 / A 0 0) * (A 0 j.succ * x j.succ)
    ring
  have hHead : (A i.succ 0 / A 0 0) * (A 0 0 * x 0) = A i.succ 0 * x 0 := by
    rw [← mul_assoc, div_mul_cancel₀ _ hp]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lownerOrdinarySchur, Fin.tail,
    sub_mul, Finset.sum_sub_distrib] at ⊢
  rw [hSum, mul_add, hHead]
  ring

/-- A nonzero pivot simultaneously identifies the remaining equations and the deleted coordinate. -/
theorem lownerOrdinary_schur_solution_iff {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (hp : A 0 0 ≠ 0)
    (V : Fin (m + 1) → ℚ) (x : Fin (n + 1) → ℚ) :
    A *ᵥ x = V ↔
      x 0 = (V 0 - lownerOrdinaryPivotTail A (Fin.tail x)) / A 0 0 ∧
        lownerOrdinarySchur A *ᵥ Fin.tail x = lownerOrdinarySchurRhs A V := by
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [lownerOrdinary_mulVec_head] at h0
    refine ⟨(eq_div_iff hp).mpr (by linarith only [h0]), ?_⟩
    funext i
    rw [lownerOrdinary_mulVec_schur A hp, h]
    rfl
  · rintro ⟨h0, hTail⟩
    have hHead : (A *ᵥ x) 0 = V 0 := by
      rw [lownerOrdinary_mulVec_head]
      have hd := (eq_div_iff hp).mp h0
      linarith only [hd]
    funext i
    refine Fin.cases hHead (fun j => ?_) i
    have h := lownerOrdinary_mulVec_schur A hp x j
    rw [hTail, hHead] at h
    unfold lownerOrdinarySchurRhs at h
    linarith only [h]

/-- The same residual block serves both image tests, with its sides exchanged. -/
theorem lownerOrdinarySchur_transpose {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    lownerOrdinarySchur A.transpose = (lownerOrdinarySchur A).transpose := by
  ext i j
  simp only [lownerOrdinarySchur, Matrix.transpose_apply]
  ring

/-- The exact contribution of one pivot to any solution's absorption pairing. -/
theorem lownerOrdinary_schur_absorption {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (hp : A 0 0 ≠ 0)
    (V : Fin (m + 1) → ℚ) (W : Fin (n + 1) → ℚ) (x : Fin (n + 1) → ℚ)
    (hx : A *ᵥ x = V) :
    W ⬝ᵥ x = W 0 * V 0 / A 0 0 +
      lownerOrdinarySchurRhs A.transpose W ⬝ᵥ Fin.tail x := by
  have hHead := ((lownerOrdinary_schur_solution_iff A hp V x).mp hx).1
  have hSum :
      (∑ j : Fin n, ((A 0 j.succ / A 0 0) * W 0) * x j.succ) =
        (W 0 / A 0 0) * lownerOrdinaryPivotTail A (Fin.tail x) := by
    rw [lownerOrdinaryPivotTail, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (A 0 j.succ / A 0 0 * W 0) * x j.succ =
      (W 0 / A 0 0) * (A 0 j.succ * x j.succ)
    ring
  simp only [dotProduct, Fin.sum_univ_succ, lownerOrdinarySchurRhs, Matrix.transpose_apply,
    Fin.tail, sub_mul, Finset.sum_sub_distrib]
  rw [hHead, hSum]
  ring

/-- The scalar contribution of a pivot at a shifted level is quadratic in that level. -/
theorem lownerOrdinary_shifted_pivot (p w₀ w₁ v₀ v₁ z : ℚ) :
    (w₁ - z * w₀) * (v₁ - z * v₀) / p =
      w₁ * v₁ / p - z * (w₀ * v₁ / p + w₁ * v₀ / p) + z ^ 2 * (w₀ * v₀ / p) := by
  ring

#print axioms lownerOrdinary_schur_solution_iff
#print axioms lownerOrdinarySchur_transpose
#print axioms lownerOrdinary_schur_absorption
#print axioms lownerOrdinary_shifted_pivot

end CatalanCore.Uniform.Content.Generic.UR
