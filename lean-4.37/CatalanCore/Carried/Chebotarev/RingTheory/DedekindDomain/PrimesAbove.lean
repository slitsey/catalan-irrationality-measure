/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DedekindDomain.Factorization

set_option autoImplicit true

public section

namespace IsDedekindDomain

variable (R : Type*) [CommRing R] (B : Type*) [CommRing B] [Algebra R B]

namespace HeightOneSpectrum

section IsDomain

variable [IsDomain R] [IsDomain B] [Algebra.IsIntegral R B]

/-- A height one prime of `B` lies over its own contraction to `R`.

Mathlib's `Ideal.over_under` is this statement for `Ideal.under`, but instance search does not see
through the `HeightOneSpectrum.asIdeal` projection to reach it, so it is registered here. Results
stated at `under R w` and consuming a `LiesOver` hypothesis, such as
`HeightOneSpectrum.valuation_liesOver`, do not fire without it. -/
instance liesOver_under (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (under R w).asIdeal :=
  ⟨under_asIdeal R w⟩

variable {R B} in
/-- A height one prime of `B` contracts to the height one prime `v` of `R` exactly when it lies
over `v`. -/
theorem under_eq_iff_liesOver {v : HeightOneSpectrum R} {w : HeightOneSpectrum B} :
    under R w = v ↔ w.asIdeal.LiesOver v.asIdeal := by
  rw [HeightOneSpectrum.ext_iff, under_asIdeal, Ideal.liesOver_iff, eq_comm]


/-- **Every height one prime of `R` lies under one of `B`**, for an integral extension of domains
with injective algebra map: contraction `HeightOneSpectrum B → HeightOneSpectrum R` is
surjective. -/
theorem under_surjective [FaithfulSMul R B] :
    Function.Surjective (under R : HeightOneSpectrum B → HeightOneSpectrum R) := by
  rintro ⟨p, hp, hp0⟩
  obtain ⟨P, hP, rfl⟩ := p.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B)
    (by simp)
  exact ⟨⟨P, hP, fun h ↦ hp0 (by rw [h, Ideal.under_bot])⟩, rfl⟩

section UnderTower

variable {A C : Type*} [CommRing A] [CommRing C] [IsDomain C]
  [Algebra A R] [Algebra R C] [Algebra A C] [IsScalarTower A R C]
  [Algebra.IsIntegral R C]

/-- Contracting a height-one prime through an intermediate integral domain agrees with direct
contraction. -/
@[simp]
theorem under_under [IsDomain A] [Algebra.IsIntegral A R] (w : HeightOneSpectrum C) :
    letI : Algebra.IsIntegral A C := Algebra.IsIntegral.trans R
    (w.under R).under A = w.under A := by
  apply asIdeal_injective
  simp only [under_asIdeal, Ideal.under_under]





end UnderTower

/-- The primes of `B` lying above a set `S` of primes of `R`: the preimage of `S` under the
contraction `HeightOneSpectrum.under R`. -/
def primesAbove (S : Set (HeightOneSpectrum R)) : Set (HeightOneSpectrum B) :=
  under R ⁻¹' S

/-- A prime of `B` lies above `S` exactly when its contraction to `R` lies in `S`. -/
@[simp]
lemma mem_primesAbove_iff (S : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ under R w ∈ S := Iff.rfl



end IsDomain

section

variable {R B}

variable (B) [FaithfulSMul R B]

/-- Only finitely many nonzero primes of a Dedekind domain `B` lie over a given nonzero
prime of `R`. The extension need not be integral, and `R` need not be Dedekind. -/
instance finite_liesOver [IsDedekindDomain B] (v : HeightOneSpectrum R) :
    Finite {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal} := by
  have h := Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := B) v.ne_bot)
  exact (h.subset (t := {w : HeightOneSpectrum B | w.asIdeal.LiesOver v.asIdeal}) fun w hw ↦
    Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (le_of_eq hw.over))).to_subtype

end

/-- Only finitely many primes of `B` lie above a finite set of primes of `R`. -/
lemma primesAbove_finite [IsDomain R] [IsDedekindDomain B] [Algebra.IsIntegral R B]
    [FaithfulSMul R B] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  refine hS.preimage' fun v _ ↦ ?_
  simp only [Set.preimage, Set.mem_singleton_iff, under_eq_iff_liesOver]
  exact Set.finite_coe_iff.mp (finite_liesOver B v)



end HeightOneSpectrum

variable [IsDomain R] [IsDedekindDomain B] [Algebra.IsIntegral R B]




end IsDedekindDomain

end
