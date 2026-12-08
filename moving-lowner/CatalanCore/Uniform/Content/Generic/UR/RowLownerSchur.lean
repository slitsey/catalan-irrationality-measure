module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerResidues

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset

section

variable {k ι bR bC r c : Type*} [Field k] [DecidableEq ι] [Fintype r] [Fintype c]

/-- Different residue blocks are orthogonal in the Schur correction
when the left and right solves are supported on their own classes. -/
theorem lownerSchur_orthogonal (D : Matrix r c k) (rowLabel : r → ι) (colLabel : c → ι)
    (hD : ∀ i j, rowLabel i ≠ colLabel j → D i j = 0)
    (a b : ι) (hab : a ≠ b) (y : r → k) (x : c → k)
    (hy : ∀ i, rowLabel i ≠ a → y i = 0)
    (hx : ∀ j, colLabel j ≠ b → x j = 0) :
    y ⬝ᵥ (D *ᵥ x) = 0 := by
  unfold dotProduct
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : rowLabel i = a
  · have hDx : (D *ᵥ x) i = 0 := by
      unfold Matrix.mulVec dotProduct
      refine Finset.sum_eq_zero fun j _ => ?_
      change D i j * x j = 0
      by_cases hj : colLabel j = b
      · rw [hD i j (by simpa [hi, hj] using hab), zero_mul]
      · rw [hx j hj, mul_zero]
    rw [hDx, mul_zero]
  · rw [hy i hi, zero_mul]

/-- All cross-class products vanish, leaving exactly one scalar
absorption correction per class. -/
theorem lownerSchur_correction (s : Finset ι) (D : Matrix r c k)
    (l : ι → bR → k) (q : ι → bC → k) (y : ι → r → k) (x : ι → c → k)
    (hz : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → y a ⬝ᵥ (D *ᵥ x b) = 0) :
    (∑ a ∈ s, vecMulVec (l a) (y a)) * D * (∑ b ∈ s, vecMulVec (x b) (q b)) =
      ∑ a ∈ s, (y a ⬝ᵥ (D *ᵥ x a)) • vecMulVec (l a) (q a) := by
  rw [Matrix.mul_sum]
  simp_rw [Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single a]
  · rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro b hb hba
    rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
      hz a ha b hb (Ne.symm hba)]
    ext i j
    simp [Matrix.vecMulVec_apply]
  · exact fun h => False.elim (h ha)

end

section Cross

variable {k ι bR bC r c : Type*} [Field k] [DecidableEq ι]
  [Fintype bR] [Fintype bC] [Fintype r] [Fintype c]
  [DecidableEq bR] [DecidableEq bC] [DecidableEq r] [DecidableEq c]

/-- A left absorption solve clears its rank-one contribution. Each
remaining right or left contribution is charged once. -/
theorem lownerSchur_failedBounds (s goodR goodC : Finset ι)
    (hR : goodR ⊆ s) (hC : goodC ⊆ s)
    (T : Matrix bR bC k) (D : Matrix r c k)
    (l : ι → bR → k) (q : ι → bC → k) (a : ι → c → k) (b : ι → r → k)
    (y : ι → r → k) (x : ι → c → k)
    (hy : ∀ z ∈ goodR, y z ᵥ* D = a z) (hx : ∀ z ∈ goodC, D *ᵥ x z = b z) :
    let U := ∑ z ∈ goodR, vecMulVec (l z) (y z)
    let V := ∑ z ∈ goodC, vecMulVec (x z) (q z)
    (fromBlocks T (∑ z ∈ s, vecMulVec (l z) (a z))
      (∑ z ∈ s, vecMulVec (b z) (q z)) D).rank ≤
        (T - U * D * V).rank + D.rank + (s \ goodR).card + (s \ goodC).card := by
  let U := ∑ z ∈ goodR, vecMulVec (l z) (y z)
  let V := ∑ z ∈ goodC, vecMulVec (x z) (q z)
  let F₁ : Matrix (bR ⊕ r) (bC ⊕ c) k :=
    ∑ z ∈ s \ goodR, vecMulVec (Sum.elim (l z) (fun _ => 0)) (Sum.elim (fun _ => 0) (a z))
  let F₂ : Matrix (bR ⊕ r) (bC ⊕ c) k :=
    ∑ z ∈ s \ goodC, vecMulVec (Sum.elim (fun _ => 0) (b z)) (Sum.elim (q z) (fun _ => 0))
  have hU : U * D = ∑ z ∈ goodR, vecMulVec (l z) (a z) := by
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [Matrix.vecMulVec_mul, hy z hz]
  have hV : D * V = ∑ z ∈ goodC, vecMulVec (b z) (q z) := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun z hz => by rw [Matrix.mul_vecMulVec, hx z hz]
  have he : fromBlocks T (∑ z ∈ s, vecMulVec (l z) (a z))
      (∑ z ∈ s, vecMulVec (b z) (q z)) D =
        fromBlocks T (U * D) (D * V) D + F₁ + F₂ := by
    rw [hU, hV, ← Finset.sum_sdiff hR (f := fun z => vecMulVec (l z) (a z)),
      ← Finset.sum_sdiff hC (f := fun z => vecMulVec (b z) (q z))]
    ext (i | i) (j | j) <;>
      simp [Matrix.fromBlocks, F₁, F₂, Matrix.sum_apply, Matrix.vecMulVec_apply, add_comm]
  rw [he]
  refine (CatalanCore.Linalg.rank_add_le' _ _).trans ?_
  apply add_le_add
  · exact (CatalanCore.Linalg.rank_add_le' _ _).trans
      (add_le_add (lownerAbsorbed_rank _ _ _ _) (CatalanCore.Linalg.rank_sum_vecMulVec_le _ _ _))
  · exact CatalanCore.Linalg.rank_sum_vecMulVec_le _ _ _

end Cross
end CatalanCore.Uniform.Content.Generic.UR
