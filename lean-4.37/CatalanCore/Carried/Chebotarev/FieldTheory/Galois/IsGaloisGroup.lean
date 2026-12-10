/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup

set_option autoImplicit true

public section

namespace IsGaloisGroup


/-- **A subgroup is the Galois group over its fixed field.** For any extension `M / K` and a
subgroup `H` of `Gal(M/K)`, the action of `H` on `M` makes it a Galois group of `M / M ^ H`. -/
instance fixedField {K M : Type*} [Field K] [Field M] [Algebra K M]
    (H : Subgroup (M ≃ₐ[K] M)) : IsGaloisGroup H ↥(IntermediateField.fixedField H) M where
  faithful := inferInstance
  commutes := ⟨fun g a b ↦ by
    -- The subgroup action evaluates the underlying automorphism, and fixed-field scalar
    -- multiplication is multiplication by the coerced field element. `change` exposes these
    -- definitions so `map_mul` and fixed-field membership apply to the resulting equality.
    change g.val (a.val * b) = a.val * g.val b
    rw [map_mul, (IntermediateField.mem_fixedField_iff H a.val).1 a.property g g.property]⟩
  isInvariant := ⟨fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩


end IsGaloisGroup
