/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.AutomorphismAction
public import CatalanCore.Carried.Chebotarev.RingTheory.Frobenius

set_option autoImplicit true

public section

open Ideal

open scoped NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable (K) in
omit [NumberField K] in
/-- **Relative Frobenius elements exist.** For a finite Galois extension `L/K` of number fields
and a nonzero prime `Q` of `𝓞 L`, some `σ ∈ Gal(L/K)` is an arithmetic Frobenius at `Q`. -/
theorem exists_isArithFrobAt {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    ∃ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ Q := by
  have : CharZero K := (algebraMap K L).charZero
  have : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (algebraMap K L).toRatAlgHom.toLinearMap
      (algebraMap K L).injective
  have : NumberField K := ⟨⟩
  let _ : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q


end NumberField

namespace AlgEquiv

variable {K L L' : Type*} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']


end AlgEquiv

namespace NumberField

/-! ### Uniqueness at unramified primes -/

/-- At an unramified prime of `𝓞 L`, two arithmetic Frobenius automorphisms of an extension
`L/K` of number fields coincide. No normality hypothesis is needed.

This is a conditional uniqueness statement and makes no existence assertion, so `Q` need not be
assumed nonzero. -/
theorem isArithFrobAt_eq_of_isUnramifiedAt {K L : Type*} [Field K] [Field L]
    [NumberField L] [Algebra K L]
    {σ τ : L ≃ₐ[K] L} {Q : Ideal (𝓞 L)} [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (hτ : IsArithFrobAt (𝓞 K) τ Q) : σ = τ := by
  have h := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ
    (Ideal.primeCompl_le_nonZeroDivisors Q)
  apply AlgEquiv.toRingEquiv_injective
  apply RingEquiv.toRingHom_injective
  -- A number field is the fraction field of its integers, so their images determine the maps.
  apply IsFractionRing.ringHom_ext (A := 𝓞 L)
  intro x
  simpa only [MulSemiringAction.toAlgHom_apply, algebraMap_smul_eq_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv] using
    congrArg (algebraMap (𝓞 L) L) (DFunLike.congr_fun h x)

/-- The Frobenius elements at an unramified prime form a subsingleton. -/
instance subsingleton_isArithFrobAt {K L : Type*} [Field K] [Field L]
    [NumberField L] [Algebra K L]
    {Q : Ideal (𝓞 L)} [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    Subsingleton {σ : L ≃ₐ[K] L // IsArithFrobAt (𝓞 K) σ Q} where
  allEq σ τ := Subtype.ext (isArithFrobAt_eq_of_isUnramifiedAt σ.property τ.property)

variable {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]



end NumberField

/-! ### Frobenius on square roots at 2

For `d ≡ 1 (mod 4)`, an arithmetic Frobenius at a prime above `2` fixes a square root of
`d` exactly when `d ≡ 1 (mod 8)`, and negates it when `d ≡ 5 (mod 8)`. The ambient field
need not be quadratic, so the result applies to each generator of a multiquadratic field.

The two roots have identical reductions in characteristic two. Instead one uses the algebraic
integer `(1 + √d) / 2`, whose conjugate is `1 - (1 + √d) / 2`; their difference has odd square
and hence is nonzero modulo the prime. This is the dyadic counterpart of the Legendre-symbol
formula for Frobenius at odd primes, and supplies its missing local input at an odd discriminant.

The classical quadratic splitting criterion is described in D. A. Cox,
*Primes of the Form x² + ny²*, §5.A.
-/

open NumberField

namespace TauCeti



end TauCeti
