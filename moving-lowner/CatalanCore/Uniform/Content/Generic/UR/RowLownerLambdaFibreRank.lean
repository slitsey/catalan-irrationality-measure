module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFibreSpaces

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

section

variable {k r c s : Type*} [Field k] [Fintype r] [Fintype c] [Fintype s] [DecidableEq s]

/-- The diagonal first form separates into its individual residue blocks. -/
theorem lownerLambda_block_apply (D : Matrix r c k) (row : r → s) (col : c → s)
    (hD : ∀ i j, row i ≠ col j → D i j = 0) (x : c → k) (a : s)
    (i : {i : r // row i = a}) :
    (D.mulVecLin x) i.val =
      ((D.submatrix (fun i : {i : r // row i = a} => i.val)
        (fun j : {j : c // col j = a} => j.val)).mulVecLin (fun j => x j.val)) i := by
  classical
  change (∑ j, D i.val j * x j) = ∑ j : {j : c // col j = a}, D i.val j.val * x j.val
  apply Finset.sum_congr_set {j : c | col j = a}
  · exact fun _ _ => rfl
  · intro j hj
    have hne : row i.val ≠ col j := fun h => hj (h.symm.trans i.property)
    rw [hD _ _ hne, zero_mul]

/-- The full first nullity is the sum of the exact local nullities. -/
theorem lownerLambda_block_finrank_ker (D : Matrix r c k) (row : r → s) (col : c → s)
    (hD : ∀ i j, row i ≠ col j → D i j = 0) :
    Module.finrank k D.mulVecLin.ker =
      ∑ a : s, Module.finrank k ((D.submatrix (fun i : {i : r // row i = a} => i.val)
        (fun j : {j : c // col j = a} => j.val)).mulVecLin.ker) := by
  classical
  let T := fun a : s => D.submatrix (fun i : {i : r // row i = a} => i.val)
    (fun j : {j : c // col j = a} => j.val)
  let f : D.mulVecLin.ker →ₗ[k] (∀ a : s, (T a).mulVecLin.ker) := {
    toFun := fun x a => ⟨fun j => x.val j.val, by
      apply LinearMap.mem_ker.mpr
      funext i
      rw [← lownerLambda_block_apply D row col hD x.val a i]
      exact congrFun (LinearMap.mem_ker.mp x.property) i.val⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext j
      exact congrFun (congrArg Subtype.val (congrFun h (col j))) ⟨j, rfl⟩
    · intro y
      let x := fun j => (y (col j)).val ⟨j, rfl⟩
      have hrestrict (a : s) (j : {j : c // col j = a}) : x j.val = (y a).val j := by
        obtain ⟨j, rfl⟩ := j
        rfl
      have hx : x ∈ D.mulVecLin.ker := by
        apply LinearMap.mem_ker.mpr
        funext i
        rw [lownerLambda_block_apply D row col hD x (row i) ⟨i, rfl⟩]
        rw [funext (hrestrict (row i))]
        exact congrFun (LinearMap.mem_ker.mp (y (row i)).property) ⟨i, rfl⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      funext a
      exact Subtype.ext (funext (hrestrict a))
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_pi_fintype k)

omit [Fintype s] [DecidableEq s] in
theorem lownerLambda_row_nullity_eq (A : Matrix r c k) :
    Fintype.card r - A.rank = Module.finrank k A.transpose.mulVecLin.ker := by
  have h := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, Module.finrank_pi] at h
  omega

/-- The row nullity of a class-diagonal matrix is the sum of the row
nullities of its blocks, including classes with no columns. -/
theorem lownerLambda_block_row_nullity (D : Matrix r c k) (row : r → s) (col : c → s)
    (hD : ∀ i j, row i ≠ col j → D i j = 0) :
    Fintype.card r - D.rank =
      ∑ a : s, (Fintype.card {i : r // row i = a} -
        (D.submatrix (fun i : {i : r // row i = a} => i.val)
          (fun j : {j : c // col j = a} => j.val)).rank) := by
  classical
  rw [lownerLambda_row_nullity_eq D,
    lownerLambda_block_finrank_ker D.transpose col row (fun j i h => hD i j h.symm)]
  exact Finset.sum_congr rfl fun a _ => (lownerLambda_row_nullity_eq (D.submatrix
    (fun i : {i : r // row i = a} => i.val) (fun j : {j : c // col j = a} => j.val))).symm

end

/-- A square class-diagonal first form has at least the positive
column-minus-row imbalance of its individual residue blocks. -/
theorem lownerLambda_fibre_corank_ge {k s : Type*} [Field k] [Fintype s] [DecidableEq s]
    {n : ℕ} (D : Matrix (Fin n) (Fin n) k) (row col : Fin n → s)
    (hD : ∀ i j, row i ≠ col j → D i j = 0) :
    (∑ a : s, ((Finset.univ.filter fun j => col j = a).card -
      (Finset.univ.filter fun i => row i = a).card)) ≤ n - D.rank := by
  classical
  have he := lownerLambda_block_row_nullity D.transpose col row (fun j i h => hD i j h.symm)
  rw [Fintype.card_fin, Matrix.rank_transpose] at he
  rw [he]
  apply Finset.sum_le_sum
  intro a _
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Nat.sub_le_sub_left (Matrix.rank_le_card_width _) _

end CatalanCore.Uniform.Content.Generic.UR
