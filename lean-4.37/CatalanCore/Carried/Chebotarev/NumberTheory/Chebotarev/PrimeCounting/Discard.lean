/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.PrimeCounting.VonMangoldt

set_option autoImplicit true

public section

namespace NumberField.Chebotarev

open Filter TauCeti
open scoped Asymptotics NumberField
open IsDedekindDomain (HeightOneSpectrum)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- The sum of three majorants for the error incurred when a Frobenius prime-power sum is restricted
to residue-degree-one primes outside a finite exceptional set is `o(x)`.

The first summand is the higher-prime-power contribution in the Frobenius fibre. The other two are
unrestricted weighted sums over all primes of absolute residue degree greater than one and all
prime powers based at an exceptional prime.
-/
theorem frobeniusDiscard_isLittleO (C : ConjClasses (L ≃ₐ[K] L))
    (T : Finset (HeightOneSpectrum (𝓞 K))) :
    (fun x : ℝ ↦ frobeniusPsi K L C x - frobeniusTheta K L C x +
        primeTheta K (higherDegreePrimes K) x +
        primePsi K (T : Set (HeightOneSpectrum (𝓞 K))) x) =o[atTop] fun x : ℝ ↦ x :=
  ((frobeniusPsi_sub_frobeniusTheta_isLittleO C).add
    (primeTheta_higherDegreePrimes_isLittleO K)).add
      (primePsi_isLittleO_of_finite T.finite_toSet)

end NumberField.Chebotarev
