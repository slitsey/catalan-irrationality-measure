module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerAbsorb

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

section

variable {k ρ bR bC r c : Type*} [Field k] [DecidableEq k] [Fintype ρ] [DecidableEq ρ]
  [Fintype bR] [Fintype bC] [Fintype r] [Fintype c]
  [DecidableEq bR] [DecidableEq bC] [DecidableEq r] [DecidableEq c]

/-- The L2 residue count after the absorbed coefficients have been
added at their common prime-field positions. -/
noncomputable def lownerClassResidueCount (D : Matrix r c k) (row : r → ρ) (col : c → ρ)
    (vr : r → k) (vc : c → k) (regular : ρ → k) : ℕ :=
  (Finset.univ.filter fun a => regular a + lownerAbsorbedCoeff D row col vr vc a ≠ 0).card

/-- L2 rank from the exact mixed blocks and the off-diagonal unit-prefix
formula. The same-class internal terms cost one row each. -/
theorem lownerClassCount_rank (T : Matrix bR bC k) (D : Matrix r c k)
    (row : r → ρ) (col : c → ρ) (vr : r → k) (vc : c → k)
    (pos : ρ → k) (regular : ρ → k) (x : bR → k) (y : bC → k)
    (hD : ∀ i j, row i ≠ col j → D i j = 0)
    (hx : ∀ i a, regular a ≠ 0 → x i ≠ pos a)
    (hy : ∀ j a, regular a ≠ 0 → y j ≠ pos a)
    (hT : ∀ i j, x i ≠ y j →
      (y j - x i) * T i j =
        (∑ a : ρ, regular a * (y j - pos a)⁻¹) - (∑ a : ρ, regular a * (x i - pos a)⁻¹)) :
    let l := fun a i => (pos a - x i)⁻¹
    let q := fun a j => (pos a - y j)⁻¹
    (fromBlocks T (∑ a : ρ, vecMulVec (l a) (lownerClassPart col vc a))
      (∑ a : ρ, vecMulVec (lownerClassPart row vr a) (q a)) D).rank ≤
      min (Fintype.card bR) (min (Fintype.card bC)
        (lownerClassResidueCount D row col vr vc regular +
          (Finset.univ.filter fun i => ∃ j, x i = y j).card)) +
      D.rank + (Finset.univ \ lownerGoodClasses D.transpose col vc).card +
      (Finset.univ \ lownerGoodClasses D row vr).card := by
  let l := fun a i => (pos a - x i)⁻¹
  let q := fun a j => (pos a - y j)⁻¹
  let κ := lownerAbsorbedCoeff D row col vr vc
  let A := lownerIndexedResidueBlock Finset.univ pos regular x y
  let C := ∑ a : ρ, κ a • vecMulVec (l a) (q a)
  let J := T - A
  let d := Finset.univ.filter fun i => ∃ j, x i = y j
  have hJ : Function.support J.row ⊆ d := by
    intro i hi
    by_contra h
    have hz : J.row i = 0 := by
      ext j
      have hne : x i ≠ y j := fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, e⟩)
      have hA := lownerIndexedResidueBlock_displacement Finset.univ pos regular x y i j
        (fun a _ => hx i a) (fun a _ => hy j a)
      exact sub_eq_zero.mpr (mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
        ((hT i j hne).trans hA.symm))
    exact hi hz
  have hminus : lownerIndexedResidueBlock Finset.univ pos κ x y = -C := by
    rw [lownerIndexedResidueBlock_unfiltered, show -C = ∑ a : ρ, -(κ a • vecMulVec (l a) (q a)) by
      simp only [C, Finset.sum_neg_distrib]]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, l, q]
    rw [show pos a - x i = -(x i - pos a) by ring,
      show pos a - y j = -(y j - pos a) by ring, inv_neg, inv_neg]
    ring
  have hEq : T - C = lownerIndexedResidueBlock Finset.univ pos (fun a => regular a + κ a) x y + J := by
    rw [lownerIndexedResidueBlock_add, hminus]
    dsimp only [A, J]
    abel
  have hr := (CatalanCore.Linalg.rank_add_le' _ _).trans
    (add_le_add (lownerIndexedResidueBlock_rank Finset.univ pos (fun a => regular a + κ a) x y)
      (Matrix.rank_le_card_of_support_subset J d hJ))
  have hr' : (T - C).rank ≤ min (Fintype.card bR) (min (Fintype.card bC)
      (lownerClassResidueCount D row col vr vc regular + d.card)) := by
    rw [hEq]
    exact le_min (Matrix.rank_le_card_height _) (le_min (Matrix.rank_le_card_width _) hr)
  exact (lownerClassSchur_rank T D row col vr vc l q hD).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hr' _) _) _)

end
end CatalanCore.Uniform.Content.Generic.UR
