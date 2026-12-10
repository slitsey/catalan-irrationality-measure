/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Int
public import CatalanCore.Carried.Chebotarev.NumberTheory.RamificationInertia.Galois
public import CatalanCore.Carried.Chebotarev.NumberTheory.RamificationInertia.Splitting

set_option autoImplicit true

public section

open NumberField Ideal Module MulAction
open scoped Pointwise

namespace NumberField

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] in
/-- In a Galois extension of number fields, the number of primes over a prime ideal of a
Dedekind base equals the relative degree iff the common ramification index and inertia degree
are both `1`. -/
theorem ncard_primesOver_eq_finrank_iff_of_isGalois {A : Type*} [CommRing A]
    [IsDedekindDomain A] [Algebra A (𝓞 L)] [Module.Finite A (𝓞 L)]
    [IsTorsionFree A (𝓞 L)] [IsGaloisGroup Gal(L/K) A (𝓞 L)] (P : Ideal A) [P.IsPrime] :
    (primesOver P (𝓞 L)).ncard = finrank K L ↔
      P.ramificationIdxIn (𝓞 L) = 1 ∧ P.inertiaDegIn (𝓞 L) = 1 := by
  rw [← IsGaloisGroup.card_eq_finrank Gal(L/K) K L]
  exact Ideal.ncard_primesOver_eq_natCard_iff_of_isGaloisGroup Gal(L/K) P




end NumberField

namespace Ideal

/-- **A full complement of primes forces unramifiedness.** If `𝓞 L` has `[L : K]` primes above a
prime ideal `𝔭` of `𝓞 K`, then every prime `Q` of `𝓞 L` above `𝔭` is unramified over `𝓞 K`.
No Galois hypothesis is needed. -/
theorem isUnramifiedAt_of_ncard_primesOver_eq_finrank {K L : Type*} [Field K]
    [Field L] [NumberField L] [Algebra K L] (𝔭 : Ideal (𝓞 K))
    (hsplit : (primesOver 𝔭 (𝓞 L)).ncard = finrank K L) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver 𝔭] : Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  have := Ideal.isPrime_of_liesOver Q 𝔭
  -- The fundamental identity `∑ e f = [L : K]` leaves no room for `e > 1` once the primes above
  -- `𝔭` already number the rank; that count is taken over the rings, so the degree of the field
  -- extension has to be transported down to `𝓞 L` over `𝓞 K` first.
  rw [← Ideal.ramificationIdx_eq_one_iff]
  exact (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank 𝔭 Q
    (by rwa [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at hsplit)).1



end Ideal
