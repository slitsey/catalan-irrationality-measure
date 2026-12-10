/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

set_option autoImplicit true

public section

namespace TauCeti

open scoped nonZeroDivisors

/-- The absolute norm on nonzero ideals of a Dedekind domain with finite quotients is Northcott.
For nonzero ideals it equals quotient cardinality, whose sublevel sets are finite by
`Ring.HasFiniteQuotients.finite_cardQuot_le`. -/
instance instNorthcottAbsNormNonZeroDivisors {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] :
    Northcott (fun I : (Ideal R)⁰ ↦ Ideal.absNorm (I : Ideal R)) := by
  constructor
  intro B
  have hfinite : {I : (Ideal R)⁰ | (I : Ideal R).cardQuot ≤ B}.Finite :=
    (Ring.HasFiniteQuotients.finite_cardQuot_le (S := R) B).preimage
      Subtype.val_injective.injOn
  refine hfinite.subset fun I hI ↦ ?_
  simpa only [Set.mem_ofPred_eq,
    Ideal.absNorm_of_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp I.property)] using hI

end TauCeti
