/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic

set_option autoImplicit true

public section

open scoped NumberField Pointwise

namespace NumberField

variable {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]

/-- **`algebraMap` intertwines the automorphism actions on `𝓞 K` and on `K`.** The action on the
ring of integers is the restriction of the action on `K` (`integralClosure.coe_smul`), so the
structure map sends `σ • z` to `σ` applied to the image of `z`.

Not named `algebraMap_smul`: that is Mathlib's unrelated `algebraMap R A r • m = r • m`. -/
@[simp] theorem algebraMap_smul_eq_apply (σ : K ≃ₐ[R] K) (z : 𝓞 K) :
    algebraMap (𝓞 K) K (σ • z) = σ (algebraMap (𝓞 K) K z) :=
  -- `integralClosure.coe_smul` proves this up to two definitional identifications:
  -- `RingOfIntegers.val` is an `abbrev` for `algebraMap`, and `AlgEquiv.smul_def` is `rfl`.
  integralClosure.coe_smul σ z

variable {M L : Type*} [Field M] [Field L] [Algebra K M] [Algebra M L] [Algebra K L]
  [IsScalarTower K M L] [Normal K M]


/-- **Restriction of automorphisms commutes with the map between rings of integers.** If `M/K`
is normal inside `L`, then acting on `𝓞 M` by the restriction of `σ ∈ Gal(L/K)` and mapping to
`𝓞 L` agrees with first mapping and then acting by `σ`. -/
@[simp]
theorem algebraMap_restrictNormal_smul (σ : L ≃ₐ[K] L) (x : 𝓞 M) :
    algebraMap (𝓞 M) (𝓞 L) (σ.restrictNormal M • x) =
      σ • algebraMap (𝓞 M) (𝓞 L) x := by
  ext
  -- Route both sides through `M`, where `AlgEquiv.restrictNormal_commutes` applies.
  simp [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 M) M L]

variable {F : Type*} [Field F] [Algebra K F]

/-- **A `K`-linear action on `F` restricts to `𝓞 F` commuting with the `𝓞 K`-action.** A group
acting on `F` by ring automorphisms that commute with the `K`-action, such as `Gal(F/K)`, fixes
`K` pointwise, so it fixes the image of `𝓞 K` in `F` and therefore commutes with multiplication
by it.

This is the relative form of Mathlib's `SMulCommClass G R (integralClosure R K)`, which for
`𝓞 F = integralClosure ℤ F` gives only the base ring `ℤ`. Neither field has to be a number
field. -/
instance RingOfIntegers.smulCommClass {G : Type*} [Group G] [MulSemiringAction G F]
    [SMulCommClass G K F] : SMulCommClass G (𝓞 K) (𝓞 F) where
  smul_comm g r x := by
    ext
    -- Expand both scalar actions into multiplication and push `g` through the product; the
    -- remaining factor is the image of `𝓞 K`, which is routed through `K`, fixed by `g`.
    simp only [Algebra.smul_def, map_mul, algebraMap.smul', smul_mul',
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, IsScalarTower.algebraMap_apply (𝓞 K) K F,
      smul_algebraMap]

variable (K F) in
/-- **The Galois action on the units of `𝓞 F`.** An automorphism of `F` over `K` acts on `𝓞 F`
by ring automorphisms, so it acts on the units `(𝓞 F)ˣ`, multiplicatively. Mathlib's
`Units.mulDistribMulActionRight` is not a global instance, since for a group acting on itself by
conjugation it would clash with `ConjAct`; here the acting group is the automorphism group, so
there is no such clash. -/
instance RingOfIntegers.unitsMulDistribMulAction : MulDistribMulAction (F ≃ₐ[K] F) (𝓞 F)ˣ :=
  Units.mulDistribMulActionRight

end NumberField

namespace AlgEquiv

variable {R K L : Type*} [Field R] [Field K] [Field L] [Algebra R K] [Algebra R L]


end AlgEquiv
