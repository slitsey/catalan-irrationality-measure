/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Maps
import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.Operations

set_option autoImplicit true


public section

namespace Ideal

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (I J : Ideal R)

/-- The `R`-submodule `I • ⊤` of `A` is stable under left multiplication by `A`: the scalars come
from the centre, so they move across a product. -/
private theorem mul_mem_smul_top (a : A) {x : A} (hx : x ∈ I • (⊤ : Submodule R A)) :
    a * x ∈ I • (⊤ : Submodule R A) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) fun y z hy hz ↦ ?_
  · have : a * r • y = r • (a * y) := by
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc]
    rw [this]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [mul_add]
    exact Submodule.add_mem _ hy hz

/-- The `R`-submodule `I • ⊤` of `A`, packaged as a left ideal of `A`. -/
private def smulTopIdeal : Ideal A where
  carrier := ↑(I • (⊤ : Submodule R A))
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' a _ hx := mul_mem_smul_top I a hx

/-- **The extension of an ideal along `algebraMap R A` is `I • ⊤`.** This is
`Ideal.smul_top_eq_map` with the commutativity of `A` removed: what replaces it is that the image
of `algebraMap R A` is central. -/
@[simp]
theorem smul_top_eq_restrictScalars_map :
    I • (⊤ : Submodule R A) = Submodule.restrictScalars R (I.map (algebraMap R A)) := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr a _ ↦ ?_) fun x hx ↦ ?_
  · rw [Algebra.smul_def, Algebra.commutes]
    exact mul_mem_left _ _ (mem_map_of_mem _ hr)
  · have h : I.map (algebraMap R A) ≤ smulTopIdeal I := by
      refine span_le.mpr ?_
      rintro - ⟨r, hr, rfl⟩
      -- `smulTopIdeal I` carries `I • ⊤` verbatim, so `Ideal A`-membership in it and
      -- `Submodule R A`-membership in `I • ⊤` are the same proposition; there is no lemma to
      -- rewrite with, because the two `SetLike` memberships differ only by that carrier field.
      change algebraMap R A r ∈ I • (⊤ : Submodule R A)
      rw [← mul_one (algebraMap R A r), ← Algebra.smul_def]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    exact h hx

/-- Membership in an extended ideal, read off the module `I • ⊤`. -/
theorem mem_map_algebraMap_iff {x : A} :
    x ∈ I.map (algebraMap R A) ↔ x ∈ I • (⊤ : Submodule R A) := by
  rw [smul_top_eq_restrictScalars_map, Submodule.restrictScalars_mem]

/-- **An extended ideal is the unit ideal only if the ideal is.** If `A` is a nontrivial
free `R`-algebra, then `IA = A` exactly when `I = R`. The algebra need not be commutative. -/
@[simp]
theorem map_algebraMap_eq_top_iff [Module.Free R A] [Nontrivial A] {I : Ideal R} :
    I.map (algebraMap R A) = ⊤ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_top _⟩
  -- The coordinate of a basis vector `bᵢ` at `i` is `1`, and coordinates carry `I • ⊤` into `I`.
  let B := Module.Free.chooseBasis R A
  obtain ⟨i⟩ := B.index_nonempty
  have hmem : B i ∈ I • (⊤ : Submodule R A) :=
    (mem_map_algebraMap_iff I).mp (h ▸ Submodule.mem_top)
  simpa [Ideal.eq_top_iff_one] using (B.coord i).apply_mem_of_mem_smul_top hmem

/-- **An extended ideal is two-sided**, because the image of `algebraMap R A` is central. -/
instance instIsTwoSidedMapAlgebraMap : (I.map (algebraMap R A)).IsTwoSided :=
  -- `I.map (algebraMap R A)` is by definition the span of the image of `I`.
  isTwoSided_span_of_subset_center (by rintro _ ⟨r, -, rfl⟩; exact Set.algebraMap_mem_center r)





end Semiring

section IntRing

variable {S : Type*} [Ring S]

/-- **The ideal `(m)` is the unit ideal only for `m = 1`**, in a nontrivial ring that is free over
`ℤ`. The ring need not be commutative. -/
theorem span_singleton_natCast_eq_top_iff [Module.Free ℤ S] [Nontrivial S] {m : ℕ} :
    span {(m : S)} = ⊤ ↔ m = 1 := by
  rw [← map_natCast (algebraMap ℤ S), ← Set.image_singleton, ← map_span,
    map_algebraMap_eq_top_iff, span_singleton_eq_top, Int.isUnit_iff_natAbs_eq,
    Int.natAbs_natCast]

end IntRing

end Ideal
