/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

set_option autoImplicit true

public section

open scoped NumberField

open Module NumberField NumberField.Units

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]







namespace Units

variable (K : Type*) [Field K] [NumberField K]

/-- **The unit rank, the complex places and one exhaust the degree.** Dirichlet's rank is
`#(InfinitePlace K) - 1` while the degree is `r₁ + 2 * r₂`, so restoring the complex places and
the one place the rank drops recovers `finrank ℚ K`.

Stated as an addition rather than as `rank K + nrComplexPlaces K = finrank ℚ K - 1`: the
subtraction on `ℕ` is truncated, and the additive form needs no positivity side condition. -/
theorem rank_add_nrComplexPlaces_add_one :
    rank K + InfinitePlace.nrComplexPlaces K + 1 = finrank ℚ K := by
  have h₁ := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h₂ := InfinitePlace.card_add_two_mul_card_eq_rank K
  -- `rank` is a truncated subtraction, so the count of places must be known to be positive.
  have h₃ : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  simp only [rank]
  omega




variable {K}







end Units

end NumberField
