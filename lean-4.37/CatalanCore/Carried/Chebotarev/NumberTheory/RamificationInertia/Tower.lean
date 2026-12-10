/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.RamificationInertia.Basic

set_option autoImplicit true

public section

open Ideal Module

namespace TauCeti.RamificationInertia

section Bounds

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Flat R S]




end Bounds

section Tower

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [Module.Finite R S] [Module.Flat S T]





end Tower

section Descent

variable {A R S : Type*} [CommRing A] [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDomain S]
  [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S] [Algebra.IsIntegral R S]
  [Module.IsTorsionFree R S] [Algebra.EssFiniteType A R] [Algebra.EssFiniteType A S]

-- Source. Recovered from the retired PR #5538, at commit
-- 70421db267d9bd6252256f873d27e99e739a931c.

/-- **Unramifiedness descends to a subring.** If an ideal `I` of the base `A` is unramified in `S`,
then every prime of an intermediate ring `R` lying over `I` is unramified over `A`. The direction
is descent, not ascent: the hypothesis is upstairs and the conclusion downstairs.

`A` and `I` are arbitrary; the hypotheses that carry the argument are the ambient ones on `R` and
`S`. Its number-field instance is `NumberField.isUnramifiedAway_of_intermediateField`, which
quantifies it over the places outside a finite set. -/
theorem isUnramifiedAt_of_isUnramifiedIn {I : Ideal A} (hur : Algebra.IsUnramifiedIn S I)
    (𝔮 : Ideal R) [𝔮.IsPrime] [𝔮.LiesOver I] :
    Algebra.IsUnramifiedAt A 𝔮 := by
  obtain ⟨P, _, _⟩ := (inferInstance : Nonempty (𝔮.primesOver S))
  have : Algebra.IsUnramifiedAt A P := hur P ‹_› (.trans P 𝔮 I)
  exact .of_liesOver A 𝔮 P

end Descent

end TauCeti.RamificationInertia
