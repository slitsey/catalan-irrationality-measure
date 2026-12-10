/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.FixedField.Inertia
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.Tower

set_option autoImplicit true

public section

open scoped NumberField Pointwise

open IntermediateField NumberField

namespace Ideal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]


/-- Below a prime `Q` of `L` unramified over `K` at which `τ`, read over `K`, is an arithmetic
Frobenius lies a prime of `E = L ^ ⟨σ⟩` of residue degree one over `K`, and `τ` is an arithmetic
Frobenius at `Q` over `E`. -/
theorem inertiaDeg_under_eq_one_and_isArithFrobAt_fixedField (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (σ : L ≃ₐ[K] L)
    (τ : L ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] L)
    (hQ : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictScalars K τ) Q) :
    (Q.under (𝓞 ↥(fixedField (Subgroup.zpowers σ)))).inertiaDeg (𝓞 K) = 1 ∧
      IsArithFrobAt (𝓞 ↥(fixedField (Subgroup.zpowers σ))) τ Q := by
  have hdeg := (inertiaDeg_under_fixedField_eq_one_iff Q _ hQ).2
    (σ.restrictScalars_mem_zpowers τ)
  exact ⟨hdeg, (NumberField.isArithFrobAt_iff_restrictScalars_eq_pow_inertiaDeg hQ τ).mpr
    (by rw [hdeg, pow_one])⟩

end Ideal
