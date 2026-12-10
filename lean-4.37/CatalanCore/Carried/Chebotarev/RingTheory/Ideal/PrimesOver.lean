/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.PrimesAbove

set_option autoImplicit true

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- A height one prime of `B` taken from the subtype of those lying over `v` lies over `v`. -/
instance liesOver_val {v : HeightOneSpectrum R}
    (w : {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal}) :
    w.val.asIdeal.LiesOver v.asIdeal :=
  w.property

variable (B) [FaithfulSMul R B]

/-- The nonzero prime ideals of `B` lying over a nonzero prime `v` of `R` are precisely
`Ideal.primesOver v.asIdeal B`. Injectivity of the algebra map ensures that an ideal lying
above `v` is nonzero; neither ring needs to be a Dedekind domain. -/
def liesOverEquivPrimesOver (v : HeightOneSpectrum R) :
    {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal} ≃ v.asIdeal.primesOver B where
  toFun w := ⟨w.val.asIdeal, w.val.isPrime, w.property⟩
  invFun Q := ⟨⟨Q.val, Q.property.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.val⟩,
      Q.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl



end IsDedekindDomain.HeightOneSpectrum

end

public section

namespace TauCeti

open IsDedekindDomain

variable (R B : Type*) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra R B] [Algebra.IsIntegral R B] [FaithfulSMul R B]

/-- Primes above a set correspond to the sigma family of primes over each member of that set.
The forward map keeps the top prime; the inverse indexes it by its contraction. -/
def sigmaPrimesOverEquivPrimesAbove (S : Set (HeightOneSpectrum R)) :
    (Σ v : S, v.val.asIdeal.primesOver B) ≃ ↥(HeightOneSpectrum.primesAbove R B S) :=
  (Equiv.sigmaCongrRight fun v : S ↦
    (HeightOneSpectrum.liesOverEquivPrimesOver B v.val).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ HeightOneSpectrum.under_eq_iff_liesOver.symm)).trans
    (Equiv.sigmaSubtypeFiberEquivSubtype (HeightOneSpectrum.under R)
      (fun w ↦ HeightOneSpectrum.mem_primesAbove_iff R B S w))




end TauCeti

namespace Ideal

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]


end Ideal
