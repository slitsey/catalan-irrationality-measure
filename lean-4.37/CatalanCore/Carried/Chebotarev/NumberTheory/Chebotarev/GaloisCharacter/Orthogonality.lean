/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.GaloisCharacter.Weight
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

set_option autoImplicit true

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

open NumberField NumberField.Chebotarev

namespace AlgEquiv

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]


open scoped Classical IsMulCommutative in
/-- **Character orthogonality for a power of the Galois character weight.** For `L / K` abelian,
`σ` a chosen element of `Gal(L/K)`, `𝔭` a height-one prime unramified in `L` and `j` a natural
number, summing `(χ σ)⁻¹` against the `j`-th power of the weight at `𝔭` gives `#Gal(L/K)` when
the `j`-th power of the Frobenius at `𝔭` is `σ`, and `0` otherwise.

This is the form the prime-power terms of a logarithmic derivative need: the weight at `𝔭 ^ j` is
`χ (Frob 𝔭) ^ j = χ (Frob 𝔭 ^ j)`, so the power lands on the Frobenius argument and the inverse
stays on the tag. -/
theorem sum_inv_mul_galoisCharacterWeight_pow_apply_of_unramified
    [IsMulCommutative (L ≃ₐ[K] L)] (σ : L ≃ₐ[K] L) (𝔭 : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) (j : ℕ) :
    haveI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * MonoidHom.galoisCharacterWeight (L := L) χ 𝔭.asIdeal ^ j =
      if (artinSymbol (L := L) 𝔭.asIdeal hur).out ^ j = σ then (Nat.card (L ≃ₐ[K] L) : ℂ)
      else 0 := by
  have hexp : Monoid.exponent (L ≃ₐ[K] L) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero ((Monoid.exponent (L ≃ₐ[K] L) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp⟩
  calc ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * MonoidHom.galoisCharacterWeight (L := L) χ 𝔭.asIdeal ^ j
      = ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * ((χ ((artinSymbol (L := L) 𝔭.asIdeal hur).out ^ j) : ℂˣ) : ℂ) :=
        Finset.sum_congr rfl fun χ _ ↦ by
          rw [MonoidHom.galoisCharacterWeight_apply_of_unramified χ 𝔭 hur, map_pow,
            Units.val_pow_eq_pow_val]
    _ = _ := CommGroup.sum_inv_mul_monoidHom_apply_eq_ite _ _


end AlgEquiv
