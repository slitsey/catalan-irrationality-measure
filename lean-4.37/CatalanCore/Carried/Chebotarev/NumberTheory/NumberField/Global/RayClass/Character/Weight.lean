/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Weight
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Character.Basic
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.WeightFiniteOrder
import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Finite

set_option autoImplicit true

public section

open NumberField IsDedekindDomain
open scoped NumberField

namespace TauCeti.GlobalNumberFields.RayClassCharacter

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-- Extend the induced evaluation `χ.onIdeals` on prime-to integral ideals by zero on all other
ideals. -/
noncomputable def toMultiplicativeIdealWeight (χ : RayClassCharacter 𝔪) :
    TauCeti.MultiplicativeIdealWeight K :=
  TauCeti.MultiplicativeIdealWeight.ofIntegralIdealsAway 𝔪.support χ.onIdeals

/-- On an ideal prime to the modulus, the extended weight equals the character value. -/
@[simp]
theorem toMultiplicativeIdealWeight_apply_of_isPrimeTo (χ : RayClassCharacter 𝔪)
    {I : Ideal (𝓞 K)} (hI : Ideal.IsPrimeTo I 𝔪.support) :
    χ.toMultiplicativeIdealWeight I =
      (χ.onIdeals ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
        (Ideal.isPrimeTo_iff.mp hI)⟩ : ℂ) :=
  TauCeti.MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo χ.onIdeals hI

/-- The extended character vanishes on ideals meeting the finite part of its modulus. -/
@[simp]
theorem toMultiplicativeIdealWeight_apply_of_not_isPrimeTo (χ : RayClassCharacter 𝔪)
    {I : Ideal (𝓞 K)} (hI : ¬ Ideal.IsPrimeTo I 𝔪.support) :
    χ.toMultiplicativeIdealWeight I = 0 :=
  TauCeti.MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_not_isPrimeTo χ.onIdeals hI

/-- The bad primes of the ideal weight are precisely the finite primes of the modulus. -/
@[simp]
theorem badPrimes_toMultiplicativeIdealWeight (χ : RayClassCharacter 𝔪) :
    χ.toMultiplicativeIdealWeight.badPrimes = 𝔪.support :=
  TauCeti.MultiplicativeIdealWeight.badPrimes_ofIntegralIdealsAway χ.onIdeals




/-- A ray class character gives a unitary ideal weight, extended by zero at bad primes. -/
noncomputable def toUnitaryIdealWeight (χ : RayClassCharacter 𝔪) :
    TauCeti.UnitaryIdealWeight K :=
  TauCeti.UnitaryIdealWeight.ofPowEqOne χ.toMultiplicativeIdealWeight
    (n := Nat.card (RayClassGroup 𝔪)) Nat.card_pos.ne' (fun 𝔭 h𝔭 ↦ by
      have hgood : Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support :=
        Ideal.isPrimeTo_asIdeal_iff.mpr (by simpa [badPrimes_toMultiplicativeIdealWeight] using h𝔭)
      rw [toMultiplicativeIdealWeight_apply_of_isPrimeTo χ hgood]
      rw [onIdeals_apply, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one',
        map_one, Units.val_one])

/-- The underlying multiplicative weight of the unitary extension. -/
@[simp]
theorem val_toUnitaryIdealWeight (χ : RayClassCharacter 𝔪) :
    χ.toUnitaryIdealWeight.val = χ.toMultiplicativeIdealWeight := by
  simp [toUnitaryIdealWeight]





end TauCeti.GlobalNumberFields.RayClassCharacter
