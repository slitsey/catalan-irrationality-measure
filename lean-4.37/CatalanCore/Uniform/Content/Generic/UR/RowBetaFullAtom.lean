module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPooledCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Module

/-- The full R-side atom of GC4 follows from the number of local
equations and the global jet budgets, over the actual residue field. -/
theorem betaPooledFullAtom {k I C J : Type*} [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq C] [DecidableEq J]
    (pool : Matrix (C ⊕ Fin 4) J k) (A : I → Finset C) (m : Fin 4 → ℕ)
    (weight : (Σ j, Fin (m j)) → I → k) :
    (∑ i, (Fintype.card J - (A i).card)) - (∑ j, m j) ≤
      finrank k (LinearMap.ker (betaPooledJetMatrix pool A m weight).mulVecLin) := by
  refine (Nat.sub_le_sub_right (Finset.sum_le_sum fun i _ => ?_) _).trans (betaPooledFullCount pool A m weight)
  apply Nat.sub_le_sub_left
  simpa only [Fintype.card_coe] using (betaPooledLocalMatrix pool (A i)).rank_le_card_height

end CatalanCore.Uniform.Content.Generic.UR
