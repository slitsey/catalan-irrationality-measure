/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.ZMod.UnitsCyclic

set_option autoImplicit true

public section

open Polynomial

namespace IsCyclotomicExtension

/-- **A nontrivial cyclotomic Galois group has nonzero level.** At level `0` the algebra map
`A → B` is surjective, so the identity is the only `A`-algebra automorphism of `B`. -/
theorem neZero_of_nontrivial_aut {n : ℕ} (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsCyclotomicExtension {n} A B] [Nontrivial (B ≃ₐ[A] B)] : NeZero n := by
  refine ⟨?_⟩
  rintro rfl
  have : Subsingleton (Subalgebra A B) := subsingleton_of_bot_eq_top <|
    (Algebra.surjective_algebraMap_iff.mp
      (isCyclotomicExtension_zero_iff.mp ‹_›)).symm
  exact not_nontrivial (B ≃ₐ[A] B) ‹_›

variable {n : ℕ} (K : Type*) [Field K] (L : Type*) [CommRing L] [IsDomain L]
  [Algebra K L] [IsCyclotomicExtension {n} K L]





end IsCyclotomicExtension

namespace IsPrimitiveRoot

variable {n : ℕ} {K : Type*} [Field K] {L : Type*} [CommRing L] [IsDomain L]
  [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}


end IsPrimitiveRoot
