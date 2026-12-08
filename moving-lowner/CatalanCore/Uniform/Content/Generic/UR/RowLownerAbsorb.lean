module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerClassCross
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerSchur

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

section

variable {k ρ r c : Type*} [Field k] [Fintype ρ] [DecidableEq ρ]
  [Fintype r] [Fintype c]

/-- Whether the indicated class vector lies in the column space. -/
def lownerSolvable (D : Matrix r c k) (v : r → k) : Prop := ∃ x, D *ᵥ x = v

/-- A column solve, with the zero vector at a failed class. -/
noncomputable def lownerSolve (D : Matrix r c k) (v : r → k) : c → k := by
  classical
  exact if h : lownerSolvable D v then h.choose else 0

theorem lownerSolve_apply (D : Matrix r c k) (v : r → k) (h : lownerSolvable D v) :
    D *ᵥ lownerSolve D v = v := by
  classical
  unfold lownerSolve
  rw [dif_pos h]
  exact h.choose_spec

theorem lownerSolve_failed (D : Matrix r c k) (v : r → k) (h : ¬ lownerSolvable D v) :
    lownerSolve D v = 0 := by
  classical
  simp [lownerSolve, h]

noncomputable def lownerGoodClasses (D : Matrix r c k) (row : r → ρ) (v : r → k) : Finset ρ := by
  classical
  exact Finset.univ.filter fun a => lownerSolvable D (lownerClassPart row v a)

@[simp] theorem lownerMem_goodClasses (D : Matrix r c k) (row : r → ρ) (v : r → k) (a : ρ) :
    a ∈ lownerGoodClasses D row v ↔ lownerSolvable D (lownerClassPart row v a) := by
  unfold lownerGoodClasses
  simp

/-- A solve supported on its own residue class. -/
noncomputable def lownerClassSolve (D : Matrix r c k) (row : r → ρ) (col : c → ρ)
    (v : r → k) (a : ρ) : c → k :=
  lownerClassPart col (lownerSolve D (lownerClassPart row v a)) a

theorem lownerClassSolve_apply (D : Matrix r c k) (row : r → ρ) (col : c → ρ)
    (hD : ∀ i j, row i ≠ col j → D i j = 0) (v : r → k) (a : ρ)
    (ha : a ∈ lownerGoodClasses D row v) :
    D *ᵥ lownerClassSolve D row col v a = lownerClassPart row v a := by
  rw [lownerClassSolve, lownerClassPart_mulVec D row col hD,
    lownerSolve_apply D _ ((lownerMem_goodClasses D row v a).mp ha)]
  ext i
  by_cases h : row i = a <;> simp [lownerClassPart, h]

theorem lownerClassSolve_failed (D : Matrix r c k) (row : r → ρ) (col : c → ρ)
    (v : r → k) (a : ρ) (ha : a ∉ lownerGoodClasses D row v) :
    lownerClassSolve D row col v a = 0 := by
  rw [lownerClassSolve, lownerSolve_failed D _ (fun h => ha ((lownerMem_goodClasses D row v a).mpr h))]
  ext i
  by_cases h : col i = a <;> simp [lownerClassPart, h]

theorem lownerClassSolve_support (D : Matrix r c k) (row : r → ρ) (col : c → ρ)
    (v : r → k) (a : ρ) (j : c) (h : col j ≠ a) :
    lownerClassSolve D row col v a j = 0 := by
  simp [lownerClassSolve, lownerClassPart, h]

end

section Rank

variable {k ρ bR bC r c : Type*} [Field k] [Fintype ρ] [DecidableEq ρ]
  [Fintype bR] [Fintype bC] [Fintype r] [Fintype c]
  [DecidableEq bR] [DecidableEq bC] [DecidableEq r] [DecidableEq c]

/-- The absorbed scalar κ on a class. A failed solve makes the contribution
zero and is accounted for separately in the rank bound. -/
noncomputable def lownerAbsorbedCoeff (D : Matrix r c k) (row : r → ρ) (col : c → ρ)
    (vr : r → k) (vc : c → k) (a : ρ) : k :=
  lownerClassSolve D.transpose col row vc a ⬝ᵥ (D *ᵥ lownerClassSolve D row col vr a)

/-- The class absorption bound on a block whose mixed entries are written
as their per-fibre outer products. -/
theorem lownerClassSchur_rank (T : Matrix bR bC k) (D : Matrix r c k)
    (row : r → ρ) (col : c → ρ) (vr : r → k) (vc : c → k)
    (l : ρ → bR → k) (q : ρ → bC → k)
    (hD : ∀ i j, row i ≠ col j → D i j = 0) :
    (fromBlocks T (∑ a : ρ, vecMulVec (l a) (lownerClassPart col vc a))
      (∑ a : ρ, vecMulVec (lownerClassPart row vr a) (q a)) D).rank ≤
      (T - ∑ a : ρ, lownerAbsorbedCoeff D row col vr vc a • vecMulVec (l a) (q a)).rank +
      D.rank + (Finset.univ \ lownerGoodClasses D.transpose col vc).card +
      (Finset.univ \ lownerGoodClasses D row vr).card := by
  let x := lownerClassSolve D row col vr
  let y := lownerClassSolve D.transpose col row vc
  let goodR := lownerGoodClasses D.transpose col vc
  let goodC := lownerGoodClasses D row vr
  have hDT (j : c) (i : r) (h : col j ≠ row i) : D.transpose j i = 0 := hD i j (Ne.symm h)
  have hy (a : ρ) (ha : a ∈ goodR) : y a ᵥ* D = lownerClassPart col vc a := by
    rw [← Matrix.mulVec_transpose]
    exact lownerClassSolve_apply _ _ _ hDT _ _ ha
  have hx (a : ρ) (ha : a ∈ goodC) : D *ᵥ x a = lownerClassPart row vr a :=
    lownerClassSolve_apply _ _ _ hD _ _ ha
  have hr := lownerSchur_failedBounds Finset.univ goodR goodC (Finset.subset_univ _)
    (Finset.subset_univ _) T D l q (lownerClassPart col vc) (lownerClassPart row vr) y x hy hx
  dsimp only at hr
  have hu : (∑ a ∈ goodR, vecMulVec (l a) (y a)) = ∑ a : ρ, vecMulVec (l a) (y a) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    rw [show y a = 0 from lownerClassSolve_failed _ _ _ _ _ ha, Matrix.vecMulVec_zero]
  have hw : (∑ a ∈ goodC, vecMulVec (x a) (q a)) = ∑ a : ρ, vecMulVec (x a) (q a) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    rw [show x a = 0 from lownerClassSolve_failed _ _ _ _ _ ha, Matrix.zero_vecMulVec]
  rw [hu, hw, lownerSchur_correction _ _ _ _ _ _ (fun a _ b _ h =>
    lownerSchur_orthogonal D row col hD a b h _ _
      (fun i hi => lownerClassSolve_support _ _ _ _ _ _ hi)
      (fun j hj => lownerClassSolve_support _ _ _ _ _ _ hj))] at hr
  exact hr

end Rank
end CatalanCore.Uniform.Content.Generic.UR
