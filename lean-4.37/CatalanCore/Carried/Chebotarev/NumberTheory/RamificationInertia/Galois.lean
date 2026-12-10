/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.AutomorphismAction
public import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.PrimesOver
import CatalanCore.Carried.Chebotarev.RingTheory.Unramified.AlgEquiv

set_option autoImplicit true

public section

open Module

namespace Ideal

open scoped Pointwise

/-- In a finite flat Galois extension of domains, the number of primes over a prime ideal
equals the order of the Galois group iff the common ramification index and inertia degree are
both `1`. -/
theorem ncard_primesOver_eq_natCard_iff_of_isGaloisGroup {A B : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    [Module.Flat A B] (G : Type*) [Group G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (P : Ideal A) [P.IsPrime] : (primesOver P B).ncard = Nat.card G ↔
      P.ramificationIdxIn B = 1 ∧ P.inertiaDegIn B = 1 := by
  have := IsGaloisGroup.finite G A B
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P B G
  rw [← mul_eq_one, ← h, left_eq_mul₀ (left_ne_zero_of_mul (h ▸ Nat.card_pos.ne'))]

section Stabilizer

open MulAction

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (G : Type*) [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]



end Stabilizer

section Conjugation

open MulAction

variable {A B G : Type*} [CommSemiring A] [Semiring B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]


end Conjugation


section DecompositionGroup

open MulAction

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [IsGaloisGroup G R S]
  [IsDomain R] [IsDomain S] [Module.Finite R S] [Module.Flat R S]

include G




end DecompositionGroup

/-- The cardinality of the inertia subgroup of `P` is the ramification index of `P` over `R`.
This is `Ideal.card_inertia_eq_ramificationIdxIn` stated with the ramification index of `P`
itself rather than with `Ideal.ramificationIdxIn` of the ideal below it. -/
theorem card_inertia_eq_ramificationIdx (R : Type*) {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain R] [IsDomain S] [Module.Finite R S] [Module.Flat R S] (G : Type*)
    [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] (P : Ideal S) [P.IsPrime]
    [Algebra.HasSeparableResidueFieldsAt R S (P.under R)] :
    Nat.card (P.inertia G) = P.ramificationIdx R :=
  have := IsGaloisGroup.finite G R S
  (card_inertia_eq_ramificationIdxIn (G := G) (P.under R) P).trans
    (ramificationIdxIn_eq_ramificationIdx (P.under R) P G)

section Unramified

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

/-- **Unramifiedness is invariant under algebra automorphisms.** Translating a prime by an
`R`-algebra action automorphism preserves unramifiedness over `R`. -/
@[simp]
theorem isUnramifiedAt_pointwise_smul_iff (Q : Ideal S) [Q.IsPrime] (g : G) :
    Algebra.IsUnramifiedAt R (g • Q) ↔ Algebra.IsUnramifiedAt R Q :=
  (MulSemiringAction.toAlgEquiv R S g).symm.isUnramifiedAt_iff_of_eq_comap
    (pointwise_smul_eq_comap Q)

end Unramified


section Inertia

variable {S : Type*} [Ring S] {G : Type*} [Group G] [MulSemiringAction G S]



end Inertia


end Ideal

namespace TauCeti

open NumberField
open scoped NumberField Pointwise

section PrimesOver

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- Restriction to rings of integers agrees with the canonical Galois action. -/
theorem coe_galRestrict_eq_toRingHom (σ : L ≃ₐ[K] L) :
    (galRestrict (𝓞 K) K L (𝓞 L) σ : 𝓞 L →+* 𝓞 L) =
      MulSemiringAction.toRingHom (L ≃ₐ[K] L) (𝓞 L) σ := by
  ext1 z
  apply RingOfIntegers.ext
  exact (algebraMap_galRestrict_apply (𝓞 K) σ z).trans
    (algebraMap_smul_eq_apply σ z).symm

/-- The action on primes above a base ideal agrees with the action on their underlying ideals. -/
@[simp]
theorem coe_smul_primesOver_ringOfIntegers {p : Ideal (𝓞 K)}
    (σ : L ≃ₐ[K] L) (P : p.primesOver (𝓞 L)) :
    (σ • P).val = σ • P.val := by
  rw [Ideal.coe_smul_primesOver_eq_map_galRestrict, Ideal.pointwise_smul_def,
    ← Ideal.map_coe, coe_galRestrict_eq_toRingHom]


/-- The Galois group acts transitively on primes above any fixed base ideal. -/
instance isPretransitive_primesOver_ringOfIntegers [IsGalois K L] {p : Ideal (𝓞 K)} :
    MulAction.IsPretransitive (L ≃ₐ[K] L) (p.primesOver (𝓞 L)) where
  exists_smul_eq P Q := by
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P.val Q.val (L ≃ₐ[K] L)
    exact ⟨σ, Subtype.ext ((coe_smul_primesOver_ringOfIntegers K L σ P).trans hσ)⟩

/-- The automorphism action on primes above a set, transported from the primes-over fibres. -/
noncomputable instance primesAboveRingOfIntegersMulAction
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    MulAction (L ≃ₐ[K] L)
      ↥(IsDedekindDomain.HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) :=
  (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S).symm.mulAction (L ≃ₐ[K] L)



end PrimesOver

end TauCeti
