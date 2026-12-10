/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.PicardGroup

set_option autoImplicit true

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

section RingEquiv

variable {R R' : Type*} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']



end RingEquiv

section Localization

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
  [IsLocalization S P]






end Localization

/-- The kernel of the principal-ideal map is the image of `Rˣ`: `toPrincipalIdeal R K u` is trivial
exactly when `u` comes from a unit of `R`. This is the left end of the ideal class exact
sequence. -/
lemma toPrincipalIdeal_eq_one_iff {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, ← coeToSubmodule_inj,
    coeToSubmodule_spanSingleton, coeToSubmodule_one, Submodule.span_singleton_eq_one_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩


end FractionalIdeal

namespace Ideal

-- Extracted from the point-to-class argument adapted from Chris Birkbeck's AINTLIB
-- (`github.com/CBirkbeck/AINTLIB`, `HasseWeil/Pic0/ToClassSurjective.lean`,
-- revision `dev/hasse-weil @ 513e83879e2f`, Apache-2.0).

end Ideal
