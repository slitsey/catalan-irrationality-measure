module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameVal

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-- Row and column potentials give a single determinant bound, since each
permutation uses every row and every column once. -/
theorem lownerTranslated_assignment_bound {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {h : ℕ}
    (A : Matrix (Fin h) (Fin h) K) (rows cols : Fin h → ℤ)
    (hedge : ∀ i j, ((rows i + cols j : ℤ) : WithTop ℤ) ≤ v (A i j)) :
    (((∑ i, rows i) + (∑ j, cols j) : ℤ) : WithTop ℤ) ≤ v A.det := by
  classical
  have hprod (σ : Equiv.Perm (Fin h)) (s : Finset (Fin h)) :
      (((∑ j ∈ s, (rows (σ j) + cols j)) : ℤ) : WithTop ℤ) ≤
        v (∏ j ∈ s, A (σ j) j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [sum_insert hj, prod_insert hj, AddValuation.map_mul, WithTop.coe_add]
      exact add_le_add (hedge (σ j) j) ih
  rw [Matrix.det_apply']
  apply AddValuation.map_le_sum v
  intro σ _
  have hσ := hprod σ univ
  rw [sum_add_distrib, Equiv.sum_comp σ rows] at hσ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · simpa [hsign] using hσ
  · simpa [hsign] using hσ

end CatalanCore.Uniform.Content.Generic.UR
