/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.FieldTheory.Galois.FixedField
public import CatalanCore.Carried.Chebotarev.NumberTheory.Cyclotomic.Adjoin

set_option autoImplicit true

public section

open IntermediateField

/-- **The fixed field of `H` carries the cyclotomic extension**, whenever `H` meets the fixers of
`K(μ_m)` trivially.

The trivial meet says exactly that `M ^ H` and `K(μ_m)` generate `M`, so adjoining a primitive
root to `M ^ H` recovers all of `M`. -/
theorem IsPrimitiveRoot.fixedField_isCyclotomicExtension_of_inf_fixingSubgroup_eq_bot
    {K M : Type*} [Field K] [Field M] [Algebra K M]
    {m : ℕ} [NeZero m] {ζ : M} (hζ : IsPrimitiveRoot ζ m) (H : Subgroup (M ≃ₐ[K] M)) [Finite H]
    (hmeet : H ⊓ (adjoin K {b : M | b ^ m = 1}).fixingSubgroup = ⊥) :
    IsCyclotomicExtension {m} (fixedField H) M := by
  set F : IntermediateField K M := fixedField H
  set Kμ : IntermediateField K M := adjoin K {b : M | b ^ m = 1}
  have hadjζ : adjoin K {ζ} = Kμ := hζ.adjoin_singleton_eq_adjoin_nth_roots
  -- a trivial meet of fixing subgroups is a sup equal to `⊤`
  have htop : F ⊔ Kμ = ⊤ := (H.fixedField_sup_eq_top_iff Kμ).mpr hmeet
  -- hence `ζ` generates `M` over `F`
  have htopF : adjoin F {ζ} = ⊤ := by
    apply restrictScalars_injective K
    rw [restrictScalars_adjoin_eq_sup, hadjζ, htop, restrictScalars_top]
  have : Algebra.IsIntegral F M := Algebra.IsIntegral.of_finite F M
  have hcyc : IsCyclotomicExtension {m} F (adjoin F {ζ}) :=
    IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension (K := F) hζ
  rw [htopF] at hcyc
  exact IsCyclotomicExtension.equiv (S := {m}) (A := F) (f := topEquiv)
