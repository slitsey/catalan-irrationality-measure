/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Exact
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Integral

set_option autoImplicit true

public section

open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- A **ray class character** of `𝔪`: a multiplicative character of `RayClassGroup 𝔪`
with values in the complex units. -/
abbrev RayClassCharacter (𝔪 : Modulus K) := RayClassGroup 𝔪 →* ℂˣ

namespace RayClassCharacter

variable {𝔪 𝔫 𝔬 : Modulus K}

/-- Evaluate a ray class character on nonzero integral ideals prime to its modulus.

The domain is `integralIdealsPrimeTo 𝔪`, rather than all integral ideals, because an ideal
meeting the finite part of the modulus has no ray class and hence no character value. -/
noncomputable def onIdeals (χ : RayClassCharacter 𝔪) : integralIdealsPrimeTo 𝔪 →* ℂˣ :=
  χ.comp (idealClass 𝔪)

/-- Evaluating a ray class character on an ideal is evaluation at the ideal's ray class. -/
@[simp]
theorem onIdeals_apply (χ : RayClassCharacter 𝔪) (I : integralIdealsPrimeTo 𝔪) :
    χ.onIdeals I = χ (idealClass 𝔪 I) :=
  by simp [onIdeals]

/-- A ray class character is determined by its values on integral ideals prime to the modulus. -/
@[ext]
theorem ext {χ ψ : RayClassCharacter 𝔪}
    (h : ∀ I : integralIdealsPrimeTo 𝔪, χ.onIdeals I = ψ.onIdeals I) : χ = ψ := by
  apply MonoidHom.ext
  intro c
  obtain ⟨I, rfl⟩ := idealClass_surjective 𝔪 c
  simpa only [onIdeals_apply] using h I









end RayClassCharacter

end TauCeti.GlobalNumberFields
