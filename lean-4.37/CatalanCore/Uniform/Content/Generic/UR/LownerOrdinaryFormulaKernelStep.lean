module

public import CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryAbsorption

import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open Matrix Finset


variable {K : Type} [Field K] [DecidableEq K]

/-- After moving the chosen row to the front, this is the joint pivot's residual block. -/
def lownerOrdinarySchurField {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) :
    Matrix (Fin m) (Fin n) K :=
  fun i j => A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ

def lownerOrdinarySchurRhsField {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    (V : Fin (m + 1) → K) : Fin m → K :=
  fun i => V i.succ - (A i.succ 0 / A 0 0) * V 0

def lownerOrdinaryPivotTailField {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    (x : Fin n → K) : K :=
  ∑ j, A 0 j.succ * x j

private theorem lownerOrdinary_mulVec_headField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (x : Fin (n + 1) → K) :
    (A *ᵥ x) 0 = A 0 0 * x 0 + lownerOrdinaryPivotTailField A (Fin.tail x) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lownerOrdinaryPivotTailField, Fin.tail]

private theorem lownerOrdinary_mulVec_schurField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0)
    (x : Fin (n + 1) → K) (i : Fin m) :
    (lownerOrdinarySchurField A *ᵥ Fin.tail x) i =
      (A *ᵥ x) i.succ - (A i.succ 0 / A 0 0) * (A *ᵥ x) 0 := by
  rw [lownerOrdinary_mulVec_headField]
  have hSum :
      (∑ j : Fin n, ((A i.succ 0 / A 0 0) * A 0 j.succ) * x j.succ) =
        (A i.succ 0 / A 0 0) * lownerOrdinaryPivotTailField A (Fin.tail x) := by
    rw [lownerOrdinaryPivotTailField, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (A i.succ 0 / A 0 0 * A 0 j.succ) * x j.succ =
      (A i.succ 0 / A 0 0) * (A 0 j.succ * x j.succ)
    ring
  have hHead : (A i.succ 0 / A 0 0) * (A 0 0 * x 0) = A i.succ 0 * x 0 := by
    rw [← mul_assoc, div_mul_cancel₀ _ hp]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lownerOrdinarySchurField, Fin.tail,
    sub_mul, Finset.sum_sub_distrib] at ⊢
  rw [hSum, mul_add, hHead]
  ring

/-- A nonzero pivot simultaneously identifies the remaining equations and the deleted coordinate. -/
theorem lownerOrdinary_schur_solution_iffField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0)
    (V : Fin (m + 1) → K) (x : Fin (n + 1) → K) :
    A *ᵥ x = V ↔
      x 0 = (V 0 - lownerOrdinaryPivotTailField A (Fin.tail x)) / A 0 0 ∧
        lownerOrdinarySchurField A *ᵥ Fin.tail x = lownerOrdinarySchurRhsField A V := by
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [lownerOrdinary_mulVec_headField] at h0
    refine ⟨(eq_div_iff hp).mpr (by linear_combination h0), ?_⟩
    funext i
    rw [lownerOrdinary_mulVec_schurField A hp, h]
    rfl
  · rintro ⟨h0, hTail⟩
    have hHead : (A *ᵥ x) 0 = V 0 := by
      rw [lownerOrdinary_mulVec_headField]
      have hd := (eq_div_iff hp).mp h0
      linear_combination hd
    funext i
    refine Fin.cases hHead (fun j => ?_) i
    have h := lownerOrdinary_mulVec_schurField A hp x j
    rw [hTail, hHead] at h
    unfold lownerOrdinarySchurRhsField at h
    linear_combination -h

/-- The same residual block serves both image tests, with its sides exchanged. -/
theorem lownerOrdinarySchur_transposeField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) :
    lownerOrdinarySchurField A.transpose = (lownerOrdinarySchurField A).transpose := by
  ext i j
  simp only [lownerOrdinarySchurField, Matrix.transpose_apply]
  ring

/-- The exact contribution of one pivot to any solution's absorption pairing. -/
theorem lownerOrdinary_schur_absorptionField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0)
    (V : Fin (m + 1) → K) (W : Fin (n + 1) → K) (x : Fin (n + 1) → K)
    (hx : A *ᵥ x = V) :
    W ⬝ᵥ x = W 0 * V 0 / A 0 0 +
      lownerOrdinarySchurRhsField A.transpose W ⬝ᵥ Fin.tail x := by
  have hHead := ((lownerOrdinary_schur_solution_iffField A hp V x).mp hx).1
  have hSum :
      (∑ j : Fin n, ((A 0 j.succ / A 0 0) * W 0) * x j.succ) =
        (W 0 / A 0 0) * lownerOrdinaryPivotTailField A (Fin.tail x) := by
    rw [lownerOrdinaryPivotTailField, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (A 0 j.succ / A 0 0 * W 0) * x j.succ =
      (W 0 / A 0 0) * (A 0 j.succ * x j.succ)
    ring
  simp only [dotProduct, Fin.sum_univ_succ, lownerOrdinarySchurRhsField, Matrix.transpose_apply,
    Fin.tail, sub_mul, Finset.sum_sub_distrib]
  rw [hHead, hSum]
  ring

/-- Kernel coordinate transport from the written Schur solution law. The pivot
    row and column are both removed, as in the simultaneous joint recurrence. -/
noncomputable def lownerOrdinarySchurKernelEquivField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0) :
    (lownerOrdinarySchurField A).mulVecLin.ker ≃ₗ[K] A.mulVecLin.ker where
  toFun x := ⟨Fin.cons ((0 - lownerOrdinaryPivotTailField A x.val) / A 0 0) x.val, by
    have hx : lownerOrdinarySchurField A *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
    apply LinearMap.mem_ker.mpr
    apply (lownerOrdinary_schur_solution_iffField A hp 0 _).mpr
    refine ⟨by simp, ?_⟩
    rw [Fin.tail_cons, hx]
    ext i
    simp [lownerOrdinarySchurRhsField]⟩
  invFun x := ⟨Fin.tail x.val, by
    apply LinearMap.mem_ker.mpr
    have h := ((lownerOrdinary_schur_solution_iffField A hp 0 x.val).mp
      (LinearMap.mem_ker.mp x.property)).2
    change lownerOrdinarySchurField A *ᵥ Fin.tail x.val = 0
    rw [h]
    ext i
    simp [lownerOrdinarySchurRhsField]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ((lownerOrdinary_schur_solution_iffField A hp 0 x.val).mp (LinearMap.mem_ker.mp x.property)).1.symm
    · rfl
  map_add' x y := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [lownerOrdinaryPivotTailField, mul_add, Finset.sum_add_distrib]
      ring
    · rfl
  map_smul' a x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (0 - (∑ k, A 0 k.succ * (a * x.val k))) / A 0 0 =
        a * ((0 - (∑ k, A 0 k.succ * x.val k)) / A 0 0)
      have hs : (∑ k, A 0 k.succ * (a * x.val k)) =
          a * (∑ k, A 0 k.succ * x.val k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hs]
      ring
    · rfl

/-- The exact moment update carried by a pivot is the pullback of the original
    moment along the kernel equivalence. This is the zero-load specialization
    of the existing Schur absorption theorem. -/
theorem lownerOrdinarySchurKernelEquiv_momentField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0)
    (W : Fin (n + 1) → K) (x : (lownerOrdinarySchurField A).mulVecLin.ker) :
    W ⬝ᵥ (lownerOrdinarySchurKernelEquivField A hp x).val =
      lownerOrdinarySchurRhsField A.transpose W ⬝ᵥ x.val := by
  have h := lownerOrdinary_schur_absorptionField A hp 0 W
    (lownerOrdinarySchurKernelEquivField A hp x).val
    (LinearMap.mem_ker.mp (lownerOrdinarySchurKernelEquivField A hp x).property)
  have ht : Fin.tail (lownerOrdinarySchurKernelEquivField A hp x).val = x.val := rfl
  simpa only [Pi.zero_apply, mul_zero, zero_div, zero_add, ht] using h

/-- A pivot preserves the exact kernel dimension on its corresponding side. -/
theorem lownerOrdinarySchurKernel_finrankField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0) :
    Module.finrank K (lownerOrdinarySchurField A).mulVecLin.ker =
      Module.finrank K A.mulVecLin.ker :=
  (lownerOrdinarySchurKernelEquivField A hp).finrank_eq

noncomputable def lownerOrdinarySchurKernelEquiv {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (hp : A 0 0 ≠ 0) :
    (lownerOrdinarySchur A).mulVecLin.ker ≃ₗ[ℚ] A.mulVecLin.ker :=
  lownerOrdinarySchurKernelEquivField A hp

theorem lownerOrdinarySchurKernelEquiv_moment {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (hp : A 0 0 ≠ 0)
    (W : Fin (n + 1) → ℚ) (x : (lownerOrdinarySchur A).mulVecLin.ker) :
    W ⬝ᵥ (lownerOrdinarySchurKernelEquiv A hp x).val =
      lownerOrdinarySchurRhs A.transpose W ⬝ᵥ x.val :=
  lownerOrdinarySchurKernelEquiv_momentField A hp W x

theorem lownerOrdinarySchurKernel_finrank {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (hp : A 0 0 ≠ 0) :
    Module.finrank ℚ (lownerOrdinarySchur A).mulVecLin.ker =
      Module.finrank ℚ A.mulVecLin.ker :=
  lownerOrdinarySchurKernel_finrankField A hp

#print axioms lownerOrdinarySchurKernelEquiv_momentField
#print axioms lownerOrdinarySchurKernelEquiv_moment
#print axioms lownerOrdinarySchurKernel_finrank
end CatalanCore.Uniform.Content.Generic.UR


