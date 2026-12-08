module

public import CatalanCore.Linalg.RankCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

section

variable {k m n : Type*} [Field k] [DecidableEq k] [Fintype m] [Fintype n] [DecidableEq n]

/-- The short rational function with given polar coefficients at the positions in s. -/
def lownerResidueFunction (s : Finset k) (residue : k → k) (t : k) : k :=
  ∑ σ ∈ s, residue σ * (t - σ)⁻¹

/-- A residue block indexed by the finite set of pole positions. -/
def lownerIndexedResidueBlock {ρ : Type*} (s : Finset ρ) (position : ρ → k)
    (residue : ρ → k) (x : m → k) (y : n → k) :
    Matrix m n k :=
  ∑ σ ∈ s.filter (fun σ => residue σ ≠ 0),
    Matrix.vecMulVec (fun i => -residue σ * (x i - position σ)⁻¹) (fun j => (y j - position σ)⁻¹)

theorem lownerIndexedResidueBlock_rank {ρ : Type*} (s : Finset ρ) (position : ρ → k)
    (residue : ρ → k) (x : m → k) (y : n → k) :
    (lownerIndexedResidueBlock s position residue x y).rank ≤ (s.filter (fun σ => residue σ ≠ 0)).card :=
  CatalanCore.Linalg.rank_sum_vecMulVec_le _ _ _

theorem lownerIndexedResidueBlock_unfiltered {ρ : Type*} (s : Finset ρ) (position : ρ → k)
    (residue : ρ → k) (x : m → k) (y : n → k) :
    lownerIndexedResidueBlock s position residue x y =
      ∑ σ ∈ s, Matrix.vecMulVec (fun i => -residue σ * (x i - position σ)⁻¹)
        (fun j => (y j - position σ)⁻¹) := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz h => ?_
  have he : residue z = 0 := by simpa [Finset.mem_filter, hz] using h
  ext i j
  simp [he, Matrix.vecMulVec_apply]

theorem lownerIndexedResidueBlock_add {ρ : Type*} (s : Finset ρ) (position : ρ → k)
    (a b : ρ → k) (x : m → k) (y : n → k) :
    lownerIndexedResidueBlock s position (fun z => a z + b z) x y =
      lownerIndexedResidueBlock s position a x y + lownerIndexedResidueBlock s position b x y := by
  simp only [lownerIndexedResidueBlock_unfiltered, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
  ring

theorem lownerIndexedResidueBlock_displacement {ρ : Type*} (s : Finset ρ) (position : ρ → k)
    (residue : ρ → k) (x : m → k) (y : n → k) (i : m) (j : n)
    (hx : ∀ z ∈ s, residue z ≠ 0 → x i ≠ position z)
    (hy : ∀ z ∈ s, residue z ≠ 0 → y j ≠ position z) :
    (y j - x i) * lownerIndexedResidueBlock s position residue x y i j =
      (∑ z ∈ s, residue z * (y j - position z)⁻¹) -
      (∑ z ∈ s, residue z * (x i - position z)⁻¹) := by
  rw [lownerIndexedResidueBlock_unfiltered, ← Finset.sum_sub_distrib]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  by_cases h : residue z = 0
  · simp [h]
  · have hxz : x i - position z ≠ 0 := sub_ne_zero.mpr (hx z hz h)
    have hyz : y j - position z ≠ 0 := sub_ne_zero.mpr (hy z hz h)
    field_simp [hxz, hyz]
    <;> ring

/-- The residue block of a function on the pole set itself. -/
def lownerResidueBlock (s : Finset k) (residue : k → k) (x : m → k) (y : n → k) :
    Matrix m n k :=
  lownerIndexedResidueBlock s id residue x y

theorem lownerResidueBlock_rank (s : Finset k) (residue : k → k) (x : m → k) (y : n → k) :
    (lownerResidueBlock s residue x y).rank ≤ (s.filter (fun σ => residue σ ≠ 0)).card :=
  lownerIndexedResidueBlock_rank _ _ _ _ _

/-- Off the pole set the two-point divided difference is the residue block. -/
theorem lownerResidueBlock_displacement (s : Finset k) (residue : k → k)
    (x : m → k) (y : n → k) (i : m) (j : n)
    (hx : ∀ σ ∈ s, residue σ ≠ 0 → x i ≠ σ)
    (hy : ∀ σ ∈ s, residue σ ≠ 0 → y j ≠ σ) :
    (y j - x i) * lownerResidueBlock s residue x y i j =
      lownerResidueFunction s residue (y j) - lownerResidueFunction s residue (x i) := by
  exact lownerIndexedResidueBlock_displacement s id residue x y i j hx hy

end

section Absorption

open Matrix

variable {k bR bC r c : Type*} [Field k]
  [Fintype bR] [Fintype bC] [Fintype r] [Fintype c]
  [DecidableEq bR] [DecidableEq bC] [DecidableEq r] [DecidableEq c]

private theorem lownerBlockDiag_rank (T : Matrix bR bC k) (D : Matrix r c k) :
    (fromBlocks T (0 : Matrix bR c k) (0 : Matrix r bC k) D).rank ≤ T.rank + D.rank := by
  have he : fromBlocks T (0 : Matrix bR c k) (0 : Matrix r bC k) D =
      fromBlocks T 0 0 0 + fromBlocks 0 0 0 D := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks]
  rw [he]
  refine (CatalanCore.Linalg.rank_add_le' _ _).trans
    (add_le_add (CatalanCore.Linalg.rank_fromBlocks_corner_le T) ?_)
  have h := Matrix.rank_submatrix
    (fromBlocks (0 : Matrix bR bC k) (0 : Matrix bR c k) (0 : Matrix r bC k) D)
    (Equiv.sumComm r bR) (Equiv.sumComm c bC)
  change (fromBlocks (0 : Matrix bR bC k) (0 : Matrix bR c k) (0 : Matrix r bC k) D).rank ≤ D.rank
  rw [← h]
  change ((fromBlocks (0 : Matrix bR bC k) (0 : Matrix bR c k) (0 : Matrix r bC k) D).submatrix
    Sum.swap Sum.swap).rank ≤ D.rank
  rw [Matrix.fromBlocks_submatrix_sum_swap_sum_swap]
  exact CatalanCore.Linalg.rank_fromBlocks_corner_le D

/-- Absorbed local blocks contribute their rank and one Schur correction
to the rank calculation on the early rectangle. No invertibility of the
local block itself is required. -/
theorem lownerAbsorbed_rank (T : Matrix bR bC k) (D : Matrix r c k)
    (U : Matrix bR r k) (V : Matrix c bC k) :
    (fromBlocks T (U * D) (D * V) D).rank ≤ (T - U * D * V).rank + D.rank := by
  let L := fromBlocks (1 : Matrix bR bR k) U (0 : Matrix r bR k) 1
  let M := fromBlocks (T - U * D * V) (0 : Matrix bR c k) (0 : Matrix r bC k) D
  let Q := fromBlocks (1 : Matrix bC bC k) (0 : Matrix bC c k) V 1
  have he : L * M * Q = fromBlocks T (U * D) (D * V) D := by
    simp [L, M, Q, Matrix.fromBlocks_multiply, mul_assoc, sub_add_cancel]
  rw [← he]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  exact lownerBlockDiag_rank _ D

/-- Rank accounting for the L2 residue count. The absorbed blocks have
the short rational Schur complement, and each omitted direction contributes
at most one outer product. -/
theorem lownerL2Rank {ι : Type*} [DecidableEq k] (poles : Finset k) (residue : k → k)
    (x : bR → k) (y : bC → k) (D : Matrix r c k)
    (U : Matrix bR r k) (V : Matrix c bC k)
    (J : Matrix bR bC k) (diagRows : Finset bR)
    (hJ : Function.support J.row ⊆ diagRows) (failed : Finset ι)
    (l : ι → (bR ⊕ r) → k) (r' : ι → (bC ⊕ c) → k) :
    (fromBlocks (lownerResidueBlock poles residue x y + J + U * D * V)
        (U * D) (D * V) D + ∑ f ∈ failed, Matrix.vecMulVec (l f) (r' f)).rank ≤
      D.rank + min (Fintype.card bR) (min (Fintype.card bC)
        ((poles.filter (fun σ => residue σ ≠ 0)).card + diagRows.card)) + failed.card := by
  let T := lownerResidueBlock poles residue x y + J
  have hT : T.rank ≤ (poles.filter (fun σ => residue σ ≠ 0)).card + diagRows.card :=
    (CatalanCore.Linalg.rank_add_le' _ _).trans
      (Nat.add_le_add (lownerResidueBlock_rank _ _ _ _) (Matrix.rank_le_card_of_support_subset _ _ hJ))
  have hT' := le_min T.rank_le_card_height (le_min T.rank_le_card_width hT)
  have hD := lownerAbsorbed_rank (T + U * D * V) D U V
  rw [add_sub_cancel_right] at hD
  have hf := CatalanCore.Linalg.rank_sum_vecMulVec_le failed l r'
  have htotal := (CatalanCore.Linalg.rank_add_le' _ _).trans (add_le_add hD hf)
  exact htotal.trans (by omega)

end Absorption

section Harmonic

variable {k : Type*} [Field k]

/-- A finite reciprocal prefix from the given positive starting argument. -/
def lownerReciprocalPrefix (k : Type*) [Field k] (a t : ℕ) : k :=
  ∑ i ∈ Finset.range t, ((i + a : ℕ) : k)⁻¹

private theorem lownerReciprocalPrefix_split (m n : ℕ) :
    lownerReciprocalPrefix k 1 (m + n) =
      lownerReciprocalPrefix k 1 m + lownerReciprocalPrefix k (m + 1) n := by
  unfold lownerReciprocalPrefix
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem lownerReciprocalPrefix_shift {a : ℕ} (ha : 0 < a) (t : ℕ) :
    lownerReciprocalPrefix k a t =
      lownerReciprocalPrefix k 1 t + lownerReciprocalPrefix k (t + 1) (a - 1) -
        lownerReciprocalPrefix k 1 (a - 1) := by
  have hl := lownerReciprocalPrefix_split (k := k) (a - 1) t
  have hr := lownerReciprocalPrefix_split (k := k) t (a - 1)
  rw [Nat.add_comm (a - 1) t, show a - 1 + 1 = a by omega] at hl
  apply eq_sub_of_add_eq
  rw [add_comm]
  exact hl.symm.trans hr

/-- The regular prefix for simple balanced arms is a short rational
function up to its constant, as in L2.1. -/
theorem lownerBalancedPrefix {ι : Type*} (s : Finset ι) (a : ι → ℕ) (c : ι → k)
    (ha : ∀ i ∈ s, 0 < a i) (hc : ∑ i ∈ s, c i = 0) (t : ℕ) :
    (∑ i ∈ s, c i * lownerReciprocalPrefix k (a i) t) =
      (∑ i ∈ s, c i * lownerReciprocalPrefix k (t + 1) (a i - 1)) -
        ∑ i ∈ s, c i * lownerReciprocalPrefix k 1 (a i - 1) := by
  calc
    _ = ∑ i ∈ s, c i * (lownerReciprocalPrefix k 1 t +
        lownerReciprocalPrefix k (t + 1) (a i - 1) - lownerReciprocalPrefix k 1 (a i - 1)) := by
      exact Finset.sum_congr rfl fun i hi => congrArg (c i * ·) (lownerReciprocalPrefix_shift (ha i hi) t)
    _ = _ := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hc, zero_mul, zero_add]

end Harmonic
end CatalanCore.Uniform.Content.Generic.UR
