module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSpecialization
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix

/-- An arbitrary selection of distinct rows from the indeterminate
pool has the rank of a uniform matroid. This uses an identity minor
specialization and works in every characteristic. -/
theorem betaUniformPool_rank {k I J T : Type*} [Field k] [Fintype J] [Fintype T]
    (rows : T ↪ I) :
    let K := FractionRing (MvPolynomial (I × J) k)
    (((Matrix.mvPolynomialX I J k).map (algebraMap (MvPolynomial (I × J) k) K)).submatrix rows id).rank =
      min (Fintype.card T) (Fintype.card J) := by
  classical
  let R := MvPolynomial (I × J) k
  let K := FractionRing R
  let ι := Fin (min (Fintype.card T) (Fintype.card J))
  let f : ι ↪ T := (Fin.castLEEmb (min_le_left _ _)).trans (Fintype.equivFin T).symm.toEmbedding
  let g : ι ↪ J := (Fin.castLEEmb (min_le_right _ _)).trans (Fintype.equivFin J).symm.toEmbedding
  let A := (Matrix.mvPolynomialX I J k).submatrix rows id
  let ψ : R →+* K := algebraMap R K
  let vals : I × J → k := fun ij => if ∃ x : ι, (rows (f x), g x) = ij then 1 else 0
  let φ : R →+* k := MvPolynomial.eval vals
  change (A.map ψ).rank = _
  apply le_antisymm (le_min (A.map ψ).rank_le_card_height (A.map ψ).rank_le_card_width)
  have hId : (A.map φ).submatrix f g = (1 : Matrix ι ι k) := by
    ext u v
    have hiff : (∃ x : ι, (rows (f x), g x) = (rows (f u), g v)) ↔ u = v := by
      constructor
      · rintro ⟨x, h⟩
        have h₁ := f.injective (rows.injective (congrArg Prod.fst h))
        have h₂ := g.injective (congrArg Prod.snd h)
        exact h₁.symm.trans h₂
      · rintro rfl
        exact ⟨u, rfl⟩
    change MvPolynomial.eval vals (MvPolynomial.X (rows (f u), g v)) = (1 : Matrix ι ι k) u v
    rw [MvPolynomial.eval_X, Matrix.one_apply]
    simp only [vals, hiff]
  have hr := Matrix.rank_submatrix_le (A.map φ) f g
  rw [hId, Matrix.rank_one, Fintype.card_fin] at hr
  exact hr.trans (betaRank_specializes φ ψ (IsFractionRing.injective R K) A)

end CatalanCore.Uniform.Content.Generic.UR
