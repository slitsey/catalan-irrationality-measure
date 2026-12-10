/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Restrict

set_option autoImplicit true

public section

namespace Set

variable {α β : Type*} (t : Set β) {f : α → β}



variable (f) in
/-- Removing the preimage of a set `Z` from a set `T` does not change the cardinality of the part
of `T` in a fiber over a point outside `Z`. -/
theorem natCard_fiber_sdiff_preimage {T : Set α} {Z : Set β} {y : β} (hy : y ∉ Z) :
    Nat.card {x // f x = y ∧ x ∈ T \ f ⁻¹' Z} = Nat.card {x // f x = y ∧ x ∈ T} :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun x ↦ by grind



end Set
