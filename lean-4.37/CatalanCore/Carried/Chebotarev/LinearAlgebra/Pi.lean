/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Pi
public import CatalanCore.Carried.Chebotarev.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit true


namespace Submodule






end Submodule

namespace LinearEquiv







section FinSnoc

variable (R : Type*) [Semiring R] {n : ℕ} (M : Fin (n + 1) → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]




end FinSnoc

section FinAppend

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] (m n : ℕ)





end FinAppend

section ExtendOfInjective

variable {R M ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {f : κ → ι}





end ExtendOfInjective

variable (R : Type*) {ι : Type*} [Semiring R] (p : ι → Prop) [DecidablePred p] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]




section FinsetUnion

variable [DecidableEq ι] {s t : Finset ι}




end FinsetUnion

end LinearEquiv

namespace LinearMap


/-- In the product bases `Pi.basis b` and `Pi.basis c`, the coordinatewise linear map
`LinearMap.piMap f` has the block-diagonal matrix whose blocks are the matrices of the `f i`.
The source and target modules, and hence the row and column index types of each block, may
differ. -/
public theorem toMatrix_piMap {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {κ κ' : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    [∀ i, Finite (κ' i)]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (c : ∀ i, Module.Basis (κ' i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    toMatrix (Pi.basis b) (Pi.basis c) (piMap f) =
      Matrix.blockDiagonal' fun i ↦ toMatrix (b i) (c i) (f i) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [toMatrix_apply', Pi.basis_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- The determinant of the coordinatewise endomorphism `LinearMap.piMap f` of a finite dependent
product of finite free modules is the product of the determinants of the `f i`. This is the
dependent-family version of Mathlib's `LinearMap.det_pi`. -/
@[simp]
public theorem det_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    (piMap f).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  rw [← det_toMatrix (Pi.basis b), toMatrix_piMap b b, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ det_toMatrix (b i) (f i)



end LinearMap

namespace Module.Basis


end Module.Basis

namespace TauCeti



variable {K ι : Type*} [Ring K] [DecidableEq ι]




section MatrixCoordinates

variable (R : Type*) [Semiring R] {ι : Type*} (κ μ : ι → Type*) (α : Type*)
  [AddCommMonoid α] [Module R α]




end MatrixCoordinates

end TauCeti
