module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaRankSpecialize
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix

section Pad

variable {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
variable {k : Type*} [Field k]

def lownerLambda_pad (A : Matrix r c k) : Matrix (r ⊕ c) (r ⊕ c) k :=
  (Matrix.fromBlocks A (0 : Matrix r r k) (0 : Matrix c c k) (0 : Matrix c r k)).reindex
    (Equiv.refl _) (Equiv.sumComm c r)

private theorem lownerLambda_pad_rank (A : Matrix r c k) :
    (lownerLambda_pad A).rank = A.rank := by
  unfold lownerLambda_pad
  rw [Matrix.rank_reindex]
  apply le_antisymm (CatalanCore.Linalg.rank_fromBlocks_corner_le A)
  have h := Matrix.rank_submatrix_le
    (Matrix.fromBlocks A (0 : Matrix r r k) (0 : Matrix c c k) (0 : Matrix c r k))
    Sum.inl Sum.inl
  exact h

private theorem lownerLambda_pad_map (A : Matrix r c ℚ) (f : ℚ → k) (h0 : f 0 = 0) :
    (lownerLambda_pad A).map f = lownerLambda_pad (A.map f) := by
  ext (i | i) (j | j) <;> simp [lownerLambda_pad, Matrix.reindex_apply, h0]

/-- Matrix augmentation tests solvability of a rational linear system,
including an empty row or column set. -/
def lownerLambda_augment (A : Matrix r c k) (v : r → k) : Matrix r (c ⊕ Unit) k :=
  Matrix.fromCols A (Matrix.of fun i (_ : Unit) => v i)

theorem lownerLambda_solve_iff_rank (A : Matrix r c k) (v : r → k) :
    (∃ x, A *ᵥ x = v) ↔ (lownerLambda_augment A v).rank = A.rank := by
  let B := lownerLambda_augment A v
  let S := Submodule.span k (Set.range A.col)
  let T := Submodule.span k (Set.range B.col)
  have hleft (j : c) : B.col (Sum.inl j) = A.col j := by
    funext i
    exact Matrix.fromCols_apply_inl A (Matrix.of fun i (_ : Unit) => v i) i j
  have hST : S ≤ T := Submodule.span_mono fun y ⟨j, hj⟩ =>
    ⟨Sum.inl j, (hleft j).trans hj⟩
  have hvT : v ∈ T := Submodule.subset_span ⟨Sum.inr (), rfl⟩
  have hR : (∃ x, A *ᵥ x = v) ↔ v ∈ S := by
    change _ ↔ v ∈ Submodule.span k (Set.range A.col)
    rw [← Matrix.range_mulVecLin]
    exact Iff.rfl
  rw [hR, ← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  constructor
  · intro hvS
    have hTS : T ≤ S := by
      apply Submodule.span_le.mpr
      rintro y ⟨j, rfl⟩
      rcases j with j | j
      · exact Submodule.subset_span ⟨j, rfl⟩
      · exact hvS
    change Module.finrank k T = Module.finrank k S
    rw [show T = S from le_antisymm hTS hST]
  · intro h
    have he : S = T := Submodule.eq_of_le_of_finrank_le hST h.le
    rwa [he]

end Pad

section Specialization

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p : ℕ}

local notation "k" => IsLocalRing.ResidueField R

/-- Fixed height for specialization of a rectangular block, without
assuming anything about its rational rank. -/
noncomputable def lownerLambda_rectangularRank_height {r c : Type*}
    [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c] (A : Matrix r c ℚ) : ℕ :=
  (lownerLambdaRankNormal (lownerLambda_pad A)).exceptionBound

theorem lownerLambda_rectangularRank_specializes {r c : Type*}
    [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)
    [CharP k p] (A : Matrix r c ℚ) (hlarge : lownerLambda_rectangularRank_height A < p) :
    (A.map (lownerQDigit k)).rank = A.rank := by
  have h := lownerLambda_rank_specializes hpv hϖ hP hvR hR
    (lownerLambdaRankNormal (lownerLambda_pad A)) hlarge
  rw [lownerLambda_pad_map, lownerLambda_pad_rank, lownerLambda_pad_rank] at h
  · exact h
  · simp [lownerQDigit]

theorem lownerLambda_solve_specializes {r c : Type*}
    [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)
    [CharP k p] (A : Matrix r c ℚ) (b : r → ℚ)
    (hA : lownerLambda_rectangularRank_height A < p)
    (hB : lownerLambda_rectangularRank_height (lownerLambda_augment A b) < p) :
    (∃ x, A.map (lownerQDigit k) *ᵥ x = fun i => lownerQDigit k (b i)) ↔ (∃ x, A *ᵥ x = b) := by
  rw [lownerLambda_solve_iff_rank, lownerLambda_solve_iff_rank,
    lownerLambda_rectangularRank_specializes hpv hϖ hP hvR hR A hA]
  have hmap : lownerLambda_augment (A.map (lownerQDigit k)) (fun i => lownerQDigit k (b i)) =
      (lownerLambda_augment A b).map (lownerQDigit k) := by
    ext i (j | j) <;> rfl
  rw [hmap, lownerLambda_rectangularRank_specializes hpv hϖ hP hvR hR _ hB]

end Specialization

end CatalanCore.Uniform.Content.Generic.UR
