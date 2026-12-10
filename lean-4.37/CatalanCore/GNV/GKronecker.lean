module

public import OAI.NumberTheory.Catalan.Estimates.PalindromicReversalMultiplicities
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace CatalanCore.GNV

open Matrix OAI.InternalCatalan
open scoped Kronecker

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] (ι : ZMod p →+* R) {n : ℕ}

/-- The block pencil `(i, l)` block `a_{l i} X + b_{l i} Z`. -/
noncomputable def blockPencil (X Z : Matrix (Fin n) (Fin n) R) : Matrix (Fin p × Fin n) (Fin p × Fin n) R :=
  fun r k => ι (palindromicTransitionMatrix p k.1 r.1) * X r.2 k.2 +
    ι (palindromicReversedTransitionMatrix p k.1 r.1) * Z r.2 k.2

theorem blockPencil_eq (X Z : Matrix (Fin n) (Fin n) R) :
    blockPencil ι X Z = ((palindromicTransitionMatrix p).map ι)ᵀ ⊗ₖ X +
      ((palindromicReversedTransitionMatrix p).map ι)ᵀ ⊗ₖ Z := by
  ext r k
  simp [blockPencil, Matrix.kroneckerMap_apply]

/-- The diagonalised pencil. -/
theorem det_diag_pencil (X Z : Matrix (Fin n) (Fin n) R) (μ : Fin p → R) :
    ((1 : Matrix (Fin p) (Fin p) R) ⊗ₖ X + (Matrix.diagonal μ) ⊗ₖ Z).det =
      ∏ i : Fin p, (X + μ i • Z).det := by
  have h : (1 : Matrix (Fin p) (Fin p) R) ⊗ₖ X + (Matrix.diagonal μ) ⊗ₖ Z =
      Matrix.reindex (Equiv.prodComm (Fin n) (Fin p)) (Equiv.prodComm (Fin n) (Fin p))
        (Matrix.blockDiagonal (fun i : Fin p => X + μ i • Z)) := by
    ext ⟨i, r⟩ ⟨l, k⟩
    by_cases h : i = l
    · subst h
      simp [Matrix.kroneckerMap_apply, Matrix.blockDiagonal_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_apply]
    · simp [Matrix.kroneckerMap_apply, Matrix.blockDiagonal_apply, Matrix.one_apply,
        Matrix.diagonal_apply, h]
  rw [h, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-- (F4): the block determinant over any commutative ring receiving `ZMod p`. -/
theorem det_blockPencil (hp2 : p ≠ 2) (X Z : Matrix (Fin n) (Fin n) R) :
    (blockPencil ι X Z).det = ι (palindromicTransitionMatrix p).det ^ n *
      (X.det * (X + Z).det ^ ((p - 1) / 2) * (X - Z).det ^ ((p - 1) / 2)) := by
  set aR := (palindromicTransitionMatrix p).map ι with haR
  set TR := (palindromicReversalMatrix p).map ι with hTR
  set S := (palindromicEigenChange p).map ι with hS
  set Si := (palindromicEigenChangeInv p).map ι with hSi
  have hrev : ((palindromicReversedTransitionMatrix p).map ι) = aR * TR := by
    rw [haR, hTR, ← Matrix.map_mul]
    rfl
  have hfac : blockPencil ι X Z =
      ((1 : Matrix (Fin p) (Fin p) R) ⊗ₖ X + TRᵀ ⊗ₖ Z) * (aRᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) := by
    rw [blockPencil_eq, hrev, Matrix.transpose_mul, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  have hdet_a : (aRᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)).det = ι (palindromicTransitionMatrix p).det ^ n := by
    rw [Matrix.det_kronecker, Matrix.det_transpose, Matrix.det_one, one_pow, mul_one,
      Fintype.card_fin, haR]
    congr 1
    rw [RingHom.map_det]
    rfl
  have hSiS : Si * S = 1 := by
    rw [hSi, hS, ← Matrix.map_mul, palindromicEigenChangeInv_mul hp2, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have hdiag : Si * TRᵀ * S = Matrix.diagonal (fun i => ι (palindromicEigenLambda p i)) := by
    have h := congrArg (fun M => M.map ι) (palindromicEigenChange_diagonalizes (p := p) hp2)
    simp only [Matrix.map_mul, Matrix.transpose_map] at h
    rw [Matrix.diagonal_map (map_zero ι)] at h
    exact h
  have hconj : (Si ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) *
      ((1 : Matrix (Fin p) (Fin p) R) ⊗ₖ X + TRᵀ ⊗ₖ Z) * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) =
      (1 : Matrix (Fin p) (Fin p) R) ⊗ₖ X +
        (Matrix.diagonal (fun i => ι (palindromicEigenLambda p i))) ⊗ₖ Z := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, hSiS, ← hdiag, Matrix.mul_assoc,
      ← Matrix.mul_assoc Si]
  have hdetS : (Si ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)).det * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.mul_kronecker_mul, hSiS, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.det_one]
  have hD : ((1 : Matrix (Fin p) (Fin p) R) ⊗ₖ X +
      (Matrix.diagonal (fun i => ι (palindromicEigenLambda p i))) ⊗ₖ Z).det =
      ((1 : Matrix (Fin p) (Fin p) R) ⊗ₖ X + TRᵀ ⊗ₖ Z).det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul]
    calc _ = ((1 : Matrix (Fin p) (Fin p) R) ⊗ₖ X + TRᵀ ⊗ₖ Z).det *
          ((Si ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)).det * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)).det) := by ring
      _ = _ := by rw [hdetS, mul_one]
  rw [hfac, Matrix.det_mul, hdet_a, ← hD, det_diag_pencil,
    palindromicEigenvalue_product hp2 (fun l : ZMod p => (X + ι l • Z).det)]
  simp only [map_zero, zero_smul, add_zero, map_one, one_smul, map_neg, neg_smul, ← sub_eq_add_neg]
  ring

end CatalanCore.GNV
