/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit true

public section

open Polynomial

namespace TauCeti

namespace FiniteField

/-- **An element of a domain over a finite field is fixed by the `q`-power map exactly when it
comes from the base field**, where `q` is the cardinality of the base. -/
@[simp]
theorem pow_card_eq_self_iff_mem_range_algebraMap {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [IsDomain L] [Algebra K L] (a : L) :
    a ^ Fintype.card K = a ↔ a ∈ Set.range (algebraMap K L) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `a` is a root of `X ^ q - X`, which splits over `K`, so `a` comes from `K`
    -- (`Splits.mem_range_of_isRoot`)
    have hsplits : (X ^ Fintype.card K - X : K[X]).Splits := by
      -- `K` is a splitting field of `X ^ q - X` over itself
      have := IsSplittingField.splits (L := K) (X ^ Fintype.card K - X : K[X])
      rwa [Algebra.algebraMap_self, Polynomial.map_id] at this
    have hroot : ((X ^ Fintype.card K - X : K[X]).map (algebraMap K L)).IsRoot a := by
      simp [h]
    rw [← RingHom.coe_range]
    exact hsplits.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) hroot
  · rintro ⟨c, rfl⟩
    rw [← map_pow, _root_.FiniteField.pow_card]

section Finite

variable {K L : Type*} [Field K] [Finite K] [CommRing L] [IsDomain L] [Algebra K L]





end Finite

/-! ### Quadratic extensions -/

section Quadratic

variable {K L : Type*} [Field K] [Finite K]

section DivisionRing

variable [DivisionRing L] [Algebra K L] [Algebra.IsQuadraticExtension K L]



end DivisionRing

variable [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]


end Quadratic



end FiniteField


end TauCeti
