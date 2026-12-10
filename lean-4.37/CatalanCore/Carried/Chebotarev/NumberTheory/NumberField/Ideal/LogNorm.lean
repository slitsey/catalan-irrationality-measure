/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Algebra.BigOperators.Associated

set_option autoImplicit true

public section

open NumberField IsDedekindDomain
open scoped NumberField
namespace TauCeti
variable {K : Type*} [Field K] [NumberField K]

/-- The absolute norms of distinct primes dividing a nonzero ideal `I` multiply to at most
`N(I)`. -/
theorem prod_absNorm_le_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    {s : Finset (Ideal (𝓞 K))} (hprime : ∀ P ∈ s, Prime P) (hdvd : ∀ P ∈ s, P ∣ I) :
    ∏ P ∈ s, Ideal.absNorm P ≤ Ideal.absNorm I := by
  rw [← map_prod]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))
    (map_dvd Ideal.absNorm (Finset.prod_primes_dvd I hprime hdvd))


end TauCeti
