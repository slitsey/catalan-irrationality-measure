/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit true

public section

noncomputable section

namespace TauCeti

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The canonical algebra map `R →+* ResidueField R` of a local ring is a local homomorphism. -/
instance isLocalHom_algebraMap_residueField : IsLocalHom (algebraMap R (ResidueField R)) :=
  ResidueField.algebraMap_eq (R := R) ▸ inferInstance

/-- The quotient of a local ring by a maximal ideal is its residue field, as an `R`-linear
equivalence sending the class of `r` to `residue R r`. -/
def quotientEquivResidueField {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) :
    (R ⧸ 𝔪) ≃ₗ[R] ResidueField R :=
  -- `𝔪` is the maximal ideal, the kernel of `residue`.
  Submodule.quotEquivOfEq _ _ (by
      ext r
      simp [eq_maximalIdeal h𝔪, ResidueField.algebraMap_eq, residue_eq_zero_iff]) ≪≫ₗ
    (Algebra.linearMap R (ResidueField R)).quotKerEquivOfSurjective residue_surjective


/-- A surjective `R₀`-algebra map `ψ : R →ₐ[R₀] L` from a local ring `R` onto a field `L` has
kernel `maximalIdeal R`, inducing an `R₀`-algebra isomorphism `ResidueField R ≃ₐ[R₀] L`. -/
def residueFieldAlgEquivOfSurjective {R₀ L : Type*} [CommRing R₀] [Algebra R₀ R] [Field L]
    [Algebra R₀ L] {ψ : R →ₐ[R₀] L} (hψ : Function.Surjective ψ) :
    ResidueField R ≃ₐ[R₀] L :=
  (Ideal.quotientEquivAlgOfEq R₀ (ker_eq_maximalIdeal ψ.toRingHom hψ).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hψ)




end TauCeti
