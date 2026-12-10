module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaUniformPool
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Module Matrix

abbrev BetaPoolField (k I J : Type*) [Field k] := FractionRing (MvPolynomial (I × J) k)

noncomputable def betaPoolSpan {k I J : Type*} [Field k] [Fintype J] (S : Finset I) :
    Submodule (BetaPoolField k I J) (J → BetaPoolField k I J) :=
  let R := MvPolynomial (I × J) k
  let A := (Matrix.mvPolynomialX I J k).map (algebraMap R (BetaPoolField k I J))
  Submodule.span _ (A.row '' (S : Set I))

theorem betaPoolSpan_finrank {k I J : Type*} [Field k] [Fintype J] (S : Finset I) :
    finrank (BetaPoolField k I J) (betaPoolSpan (k := k) (J := J) S) = min S.card (Fintype.card J) := by
  let R := MvPolynomial (I × J) k
  let A := (Matrix.mvPolynomialX I J k).map (algebraMap R (BetaPoolField k I J))
  let e : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hr : Set.range (A.submatrix e id).row = A.row '' (S : Set I) := by
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  let K := BetaPoolField k I J
  calc
    _ = finrank K (Submodule.span K (Set.range (A.submatrix e id).row)) :=
      congrArg (fun D : Set (J → K) => finrank K (Submodule.span K D)) hr.symm
    _ = (A.submatrix e id).rank := Matrix.finrank_span_range_row _
    _ = _ := by simpa only [Fintype.card_coe] using betaUniformPool_rank (k := k) (J := J) e

theorem betaPoolSpan_union {k I J : Type*} [Field k] [Fintype J] [DecidableEq I] (S T : Finset I) :
    betaPoolSpan (k := k) (J := J) (S ∪ T) = betaPoolSpan S ⊔ betaPoolSpan T := by
  simp only [betaPoolSpan, Finset.coe_union, Set.image_union, Submodule.span_union]

/-- The exact two-flat intersection in GC3. -/
theorem betaPoolSpan_meet {k I J : Type*} [Field k] [Fintype J] [DecidableEq I] (S T : Finset I) :
    finrank (BetaPoolField k I J) ((betaPoolSpan (k := k) (J := J) S ⊓ betaPoolSpan T) :
      Submodule (BetaPoolField k I J) (J → BetaPoolField k I J)) =
      min S.card (Fintype.card J) + min T.card (Fintype.card J) - min (S ∪ T).card (Fintype.card J) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (betaPoolSpan (k := k) (J := J) S) (betaPoolSpan T)
  rw [← betaPoolSpan_union, betaPoolSpan_finrank, betaPoolSpan_finrank, betaPoolSpan_finrank] at h
  omega

/-- The forced intersection estimate used for F1. It applies inside
any finite ambient subspace and does not require a generic choice. -/
theorem betaIntersection_lower {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] {U W S : Submodule k V} (hU : U ≤ S) (hW : W ≤ S) :
    finrank k U + finrank k W - finrank k S ≤ finrank k (U ⊓ W : Submodule k V) := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hu := Submodule.finrank_mono (sup_le hU hW)
  omega

end CatalanCore.Uniform.Content.Generic.UR
