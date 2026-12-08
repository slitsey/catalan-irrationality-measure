module

public import CatalanCore.Uniform.Content.Generic.UR.ArmResidueError
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- Convert the weighted residue contribution and finite determinant score to
the rounded lower valuation consumed by the class expression. -/
theorem armResidue_weighted_floor {ι σ : Type*} [DecidableEq σ] [Fintype σ]
    (W : Finset ι) (good : ι → Finset σ) (mass : ι → ℝ) (weight : ι → ℕ)
    (score : σ → ℕ) {E base : ℝ} {L debit : ℕ} {value : WithTop ℤ} (hE : 0 ≤ E)
    (hdisj : (W : Set ι).PairwiseDisjoint good)
    (hsize : ∀ i ∈ W, mass i - E ≤ ((good i).card : ℝ))
    (hbound : ∀ i ∈ W, weight i ≤ L)
    (hs : ∀ i ∈ W, ∀ s ∈ good i, weight i ≤ score s)
    (hDebit : (debit : ℝ) ≤ base)
    (hDet : ((((∑ s : σ, score s : ℕ) : ℤ) - (debit : ℤ) : ℤ) : WithTop ℤ) ≤ value) :
    (⌊(∑ i ∈ W, mass i * (weight i : ℝ)) - base - (W.card : ℝ) * (L : ℝ) * E⌋ :
      WithTop ℤ) ≤ value := by
  let q : ℤ := ((∑ s : σ, score s : ℕ) : ℤ) - (debit : ℤ)
  have hCount := armResidue_weighted_count W good mass weight score hE hdisj hsize hbound hs
  have hQ : (q : ℝ) = (∑ s : σ, (score s : ℝ)) - debit := by
    simp [q, Int.cast_sub, Nat.cast_sum]
  have hle : (∑ i ∈ W, mass i * (weight i : ℝ)) - base - (W.card : ℝ) * (L : ℝ) * E ≤
      (q : ℝ) := by
    rw [hQ]
    linarith only [hCount, hDebit]
  have hw := Int.floor_mono hle
  rw [Int.floor_intCast] at hw
  exact (WithTop.coe_le_coe.mpr hw).trans hDet

#print axioms armResidue_weighted_floor

end CatalanCore.Uniform.Content.Generic.UR
