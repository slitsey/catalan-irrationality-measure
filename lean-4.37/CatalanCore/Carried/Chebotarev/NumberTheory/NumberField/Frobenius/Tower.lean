/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.DecompositionGroup

set_option autoImplicit true

public section

open Ideal

open scoped NumberField Pointwise

namespace NumberField

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]



end

section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

section

variable {M : Type*} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
  {Q : Ideal (𝓞 L)} [Q.IsPrime]

/-- A Galois tower `K ⊆ M ⊆ L` with an arithmetic Frobenius `σ ∈ Gal(L/K)` at `Q` has an
arithmetic Frobenius `τ ∈ Gal(L/M)` at `Q`. The lower fields need no number-field hypothesis:
they inherit it from `L`. -/
private theorem exists_isArithFrobAt_tower {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    ∃ τ : L ≃ₐ[M] L, IsArithFrobAt (𝓞 M) τ Q := by
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : NumberField K := NumberField.of_tower ℚ L K
  have : CharZero M := RingHom.charZero (algebraMap M L)
  have : NumberField M := NumberField.of_tower ℚ L M
  exact exists_isArithFrobAt M Q hσ.ne_bot

/-- **Raising the base field raises the Frobenius to the residue degree.** For number fields
`K ⊆ M ⊆ L` with `L / K` and `L / M` Galois and `Q` a prime of `𝓞 L` unramified over `𝓞 K`, the
restriction to `Gal(L/K)` of an arithmetic Frobenius `τ ∈ Gal(L/M)` at `Q` is the
`f(𝔓/𝔭)`-th power of an arithmetic Frobenius `σ ∈ Gal(L/K)` at `Q`, where
`𝔓 = Q ∩ 𝓞 M` and `𝔭 = Q ∩ 𝓞 K`.

The exponent is the residue degree of `𝔓` over `𝓞 K`, and it is a power: the residue field of `𝔓`
has `𝔑𝔭 ^ f(𝔓/𝔭)` elements, so the two Frobenius elements have residue actions `x ↦ x ^ 𝔑𝔭` and
`x ↦ x ^ 𝔑𝔭 ^ f(𝔓/𝔭)`. Both sides are read inside `Gal(L/K)`, where `τ` is placed by
`AlgEquiv.restrictScalars`. -/
theorem restrictScalars_eq_pow_inertiaDeg [Algebra.IsUnramifiedAt (𝓞 K) Q]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    {τ : L ≃ₐ[M] L} (hτ : IsArithFrobAt (𝓞 M) τ Q) :
    AlgEquiv.restrictScalars K τ = σ ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K) := by
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : NumberField K := NumberField.of_tower ℚ L K
  have : CharZero M := RingHom.charZero (algebraMap M L)
  have : NumberField M := NumberField.of_tower ℚ L M
  have _ : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hσ.ne_bot inferInstance
  have _ : (Q.under (𝓞 M)).IsMaximal := isMaximal_under_of_isIntegral_of_isMaximal Q
  have _ : (Q.under (𝓞 K)).IsMaximal := isMaximal_under_of_isIntegral_of_isMaximal Q
  have _ : (Q.under (𝓞 M)).LiesOver (Q.under (𝓞 K)) := ⟨by rw [Ideal.under_under]⟩
  -- The residue field of `𝔓` has `𝔑𝔭 ^ f(𝔓/𝔭)` elements.
  have hcard : Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) =
      Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K) := by
    have := Ideal.cardQuot_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 M)
      (Q.under (𝓞 K)) (Q.under (𝓞 M))
    simpa [Submodule.cardQuot_apply] using this.symm
  have hrestrict (x : 𝓞 L) : (AlgEquiv.restrictScalars K τ) • x = τ • x := by
    -- No public lemma states this for the induced actions on `𝓞 L`; it is definitional because
    -- `AlgEquiv.restrictScalars` preserves the underlying ring equivalence.
    rfl
  have hrestrictQ : (AlgEquiv.restrictScalars K τ) • Q = τ • Q := by
    rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def]
    apply congrArg fun f ↦ Q.map f
    ext x
    exact congrArg (algebraMap (𝓞 L) L) (hrestrict x)
  have hcong (x : 𝓞 L) :
      (AlgEquiv.restrictScalars K τ) • x -
        (σ ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K)) • x ∈ Q := by
    have hres : Ideal.Quotient.mk Q (τ • x) =
        Ideal.Quotient.mk Q x ^ Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) := hτ.mk_apply x
    rw [← Ideal.Quotient.eq, hrestrict, hσ.mk_pow_smul, hres, hcard]
  have key : Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
      ⟨AlgEquiv.restrictScalars K τ, by
        rw [MulAction.mem_stabilizer_iff, hrestrictQ]
        exact MulAction.mem_stabilizer_iff.mp hτ.mem_stabilizer⟩ =
      Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
        ⟨σ ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K), pow_mem hσ.mem_stabilizer _⟩ := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa [MulAction.subgroup_smul_def, Ideal.Quotient.eq] using hcong x
  exact congrArg Subtype.val (Ideal.stabilizerHom_injective_of_isUnramifiedAt Q key)

/-- **The relative Frobenius restricts to exactly that power.** An element of `Gal(L/M)` is an
arithmetic Frobenius at `Q` precisely when its restriction to `Gal(L/K)` is the
`f(𝔓/𝔭)`-th power of a fixed arithmetic Frobenius `σ ∈ Gal(L/K)` at `Q`.

The converse direction is uniqueness rather than a second computation: a Frobenius of `Gal(L/M)`
at `Q` exists, is carried to `σ ^ f(𝔓/𝔭)` by `restrictScalars_eq_pow_inertiaDeg`, and
`AlgEquiv.restrictScalars` is injective. -/
theorem isArithFrobAt_iff_restrictScalars_eq_pow_inertiaDeg
    [Algebra.IsUnramifiedAt (𝓞 K) Q]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) (τ : L ≃ₐ[M] L) :
    IsArithFrobAt (𝓞 M) τ Q ↔
      AlgEquiv.restrictScalars K τ = σ ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K) := by
  refine ⟨restrictScalars_eq_pow_inertiaDeg hσ, fun h ↦ ?_⟩
  obtain ⟨τ₀, hτ₀⟩ := exists_isArithFrobAt_tower (M := M) hσ
  have : τ = τ₀ := AlgEquiv.restrictScalars_injective K
    (h.trans (restrictScalars_eq_pow_inertiaDeg hσ hτ₀).symm)
  exact this ▸ hτ₀



end


end

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {M : Type*} [Field M] [NumberField M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]


end

section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
  {M : Type*} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
  {Q : Ideal (𝓞 L)} [Q.IsPrime]

/-- **A relative Frobenius at residue degree one restricts to an absolute one.**  If `Q ∩ 𝓞 M`
has residue degree one over `𝓞 K`, then the restriction to `Gal(L/K)` of an arithmetic Frobenius
of `Gal(L/M)` at `Q` is itself an arithmetic Frobenius at `Q` over `𝓞 K`.

Residue degree one says the two residue fields have the same size, and restricting scalars does
not move the automorphism, so the two Frobenius conditions are the same condition. Neither
`L / K` Galois nor `Q` unramified is needed: this is a statement about `Q` alone. -/
theorem isArithFrobAt_restrictScalars_of_inertiaDeg_eq_one
    {τ : L ≃ₐ[M] L} (hτ : IsArithFrobAt (𝓞 M) τ Q)
    (hf : (Q.under (𝓞 M)).inertiaDeg (𝓞 K) = 1) :
    IsArithFrobAt (𝓞 K) (AlgEquiv.restrictScalars K τ) Q := by
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : NumberField K := NumberField.of_tower ℚ L K
  have : CharZero M := RingHom.charZero (algebraMap M L)
  have : NumberField M := NumberField.of_tower ℚ L M
  have _ : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hτ.ne_bot inferInstance
  have _ : (Q.under (𝓞 M)).IsMaximal := isMaximal_under_of_isIntegral_of_isMaximal Q
  have _ : (Q.under (𝓞 K)).IsMaximal := isMaximal_under_of_isIntegral_of_isMaximal Q
  have _ : (Q.under (𝓞 M)).LiesOver (Q.under (𝓞 K)) := ⟨by rw [Ideal.under_under]⟩
  -- At residue degree one the `𝓞 M`-residue field and the `𝓞 K`-residue field have equal size.
  have hcard : Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) = Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
    have := Ideal.cardQuot_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 M)
      (Q.under (𝓞 K)) (Q.under (𝓞 M))
    simpa [Submodule.cardQuot_apply, hf] using this.symm
  intro x
  -- `AlgEquiv.restrictScalars` leaves the action on `𝓞 L` alone, so only the exponents differ.
  exact hcard ▸ hτ x

end

/-! ### Trivial relative Frobenius elements

A prime that is already inert enough over `ℚ` has trivial relative Frobenius: if the absolute
Frobenius `ρ` at `Q` has `ρ ^ n = 1` and the residue field of `Q ∩ 𝓞 M` has `p ^ n` elements, then
the residue action of the relative Frobenius, raising to the power `p ^ n`, is the identity.
-/

section

variable {L : Type*} [Field L] [NumberField L] {M : Type*} [Field M] [Algebra M L]
  {Q : Ideal (𝓞 L)}


variable [Q.IsPrime]


end

end NumberField
