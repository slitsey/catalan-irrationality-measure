module

public import CatalanCore.Content.HankelCorank
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix

/-- Padding a rectangular relation matrix into a square matrix does
not change its rank. -/
theorem betaRank_padded {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J K) :
    (Matrix.fromBlocks (0 : Matrix I I K) A (0 : Matrix J I K) (0 : Matrix J J K)).rank = A.rank := by
  let E : Matrix (I ⊕ J) I K := Matrix.of fun i j => Sum.elim (fun i => if i = j then 1 else 0) (fun _ => 0) i
  let F : Matrix J (I ⊕ J) K := Matrix.of fun i j => Sum.elim (fun _ => 0) (fun j => if i = j then 1 else 0) j
  let P := Matrix.fromBlocks (0 : Matrix I I K) A (0 : Matrix J I K) (0 : Matrix J J K)
  have hE : E * A * F = P := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [E, F, P, Matrix.mul_apply]
  have hA : P.submatrix Sum.inl Sum.inr = A := by
    ext i j
    rfl
  apply le_antisymm
  · change P.rank ≤ A.rank
    rw [← hE]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · change A.rank ≤ P.rank
    rw [← hA]
    exact Matrix.rank_submatrix_le _ _ _

private theorem betaPadded_map {R F I J : Type*} [CommRing R] [CommRing F] (f : R →+* F)
    (A : Matrix I J R) :
    (Matrix.fromBlocks (0 : Matrix I I R) A (0 : Matrix J I R) (0 : Matrix J J R)).map f =
      Matrix.fromBlocks (0 : Matrix I I F) (A.map f) (0 : Matrix J I F) (0 : Matrix J J F) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- Rank semicontinuity for the rectangular matrix of pooled conditions,
using the shared determinant-minor specialization theorem. -/
theorem betaRank_specializes {R K L I J : Type*} [CommRing R] [IsDomain R]
    [Field K] [Field L] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (φ : R →+* L) (ψ : R →+* K) (hψ : Function.Injective ψ) (A : Matrix I J R) :
    (A.map φ).rank ≤ (A.map ψ).rank := by
  simpa only [betaPadded_map, betaRank_padded] using CatalanCore.Content.rank_map_le φ ψ hψ
    (Matrix.fromBlocks (0 : Matrix I I R) A (0 : Matrix J I R) (0 : Matrix J J R))

end CatalanCore.Uniform.Content.Generic.UR
