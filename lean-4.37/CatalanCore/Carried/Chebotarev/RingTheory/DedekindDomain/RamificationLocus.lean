/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite

set_option autoImplicit true

public section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace Algebra

variable (A B : Type*) [CommRing A] [IsDedekindDomain A] [CommRing B] [Algebra A B]
  [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- **A module-finite, torsion-free extension of Dedekind domains whose fraction-field extension
is separable ramifies at only finitely many primes**: the complement of
`Algebra.unramifiedLocus` is finite. A ramified prime divides the different ideal, which is
nonzero and so, being an ideal of a Dedekind domain, has finitely many divisors. -/
theorem finite_compl_unramifiedLocus : (unramifiedLocus A B)ᶜ.Finite := by
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (differentIdeal_ne_bot (A := A) (B := B))
  refine .of_finite_image (.subset (s := {I | I ∣ differentIdeal A B}) (Set.toFinite _) ?_)
    fun _ _ _ _ ↦ PrimeSpectrum.ext
  rintro _ ⟨p, hp, rfl⟩
  exact dvd_differentIdeal_iff.mpr hp

end Algebra

end
