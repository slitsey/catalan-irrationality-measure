/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Cancellation
public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Basic
import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Character.Cancellation

set_option autoImplicit true

public section

open IsDedekindDomain TauCeti TauCeti.GlobalNumberFields NumberField.Chebotarev
open scoped nonZeroDivisors NumberField

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K] {F : Type*} [Field F] [NumberField F]
  [Algebra K F] {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} K F] [IsGalois K F]

-- The Galois weight with the Euler factors at the primes dividing `m` deleted is the unitary
-- weight of the ray class character `χ ∘ cyclotomicArtin K F m`.
private theorem restrictAway_galoisCharacterUnitaryWeight (χ : (F ≃ₐ[K] F) →* ℂˣ) :
    (galoisCharacterUnitaryWeight (L := F) χ).restrictAway
        ((cyclotomicModulus K m).support : Set (HeightOneSpectrum (𝓞 K)))
        (cyclotomicModulus K m).support.finite_toSet =
      RayClassCharacter.toUnitaryIdealWeight (χ.comp (cyclotomicArtin K F m)) := by
  classical
  apply Subtype.ext
  ext I
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
    val_galoisCharacterUnitaryWeight, RayClassCharacter.val_toUnitaryIdealWeight]
  by_cases hI : Ideal.IsPrimeTo I (cyclotomicModulus K m).support
  · simp only [hI, ite_true]
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hI]
    exact galoisCharacterWeight_eq_onIdeals_cyclotomicArtin χ
      ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩
  · simp only [hI, ite_false]
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hI]

/-- **Cancellation for a cyclotomic Galois character, away from the level.** For `F = K(μ_m)`
and a character `χ` of `Gal(F/K)` whose ray class character `χ ∘ cyclotomicArtin K F m` is
nontrivial, the ideal weight of `χ` with the Euler factors at the primes dividing `m` deleted has
cancellation. -/
theorem hasCancellation_restrictAway_galoisCharacterUnitaryWeight (χ : (F ≃ₐ[K] F) →* ℂˣ)
    (hχ : χ.comp (cyclotomicArtin K F m) ≠ 1) :
    HasCancellation ((galoisCharacterUnitaryWeight (L := F) χ).restrictAway
      ((cyclotomicModulus K m).support : Set (HeightOneSpectrum (𝓞 K)))
      (cyclotomicModulus K m).support.finite_toSet) := by
  rw [restrictAway_galoisCharacterUnitaryWeight]
  exact RayClassCharacter.hasCancellation_toUnitaryIdealWeight hχ

end MonoidHom
