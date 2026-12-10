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
public import CatalanCore.Carried.Chebotarev.FieldTheory.Galois.FixedField
public import CatalanCore.Carried.Chebotarev.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.Galois
import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.AutomorphismAction

set_option autoImplicit true

public section

open IntermediateField

open scoped NumberField Pointwise

namespace AlgEquiv

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The rebundled automorphism acts as `σ` on ideals.**  `AlgEquiv.toFixedFieldAlgEquiv σ` is
`σ` with its base field changed, so it induces the same action on the ideals of `𝓞 L`. -/
@[simp]
theorem toFixedFieldAlgEquiv_smul_ideal (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) :
    (toFixedFieldAlgEquiv σ) • Q = σ • Q := by
  rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def]
  refine congrArg (Ideal.map · Q) (RingHom.ext fun x ↦ NumberField.RingOfIntegers.ext ?_)
  simp only [MulSemiringAction.toRingHom_apply, NumberField.algebraMap_smul_eq_apply,
    toFixedFieldAlgEquiv_apply]

end AlgEquiv

namespace Subgroup

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The Galois correspondence does not move points.**  For a subgroup `H` of `Gal(L/K)`, the
automorphism of `L` over `L ^ H` attached to `τ ∈ H` is `τ` itself on elements. -/
@[simp]
theorem coe_subgroupEquivAlgEquiv (H : Subgroup (L ≃ₐ[K] L)) (τ : ↥H) (x : L) :
    subgroupEquivAlgEquiv H τ x = (τ : L ≃ₐ[K] L) x :=
  rfl

/-- **The Galois correspondence does not move ideals.**  For a subgroup `H` of `Gal(L/K)`, the
automorphism of `L` over `L ^ H` attached to `τ ∈ H` acts on the ideals of `𝓞 L` exactly as `τ`
acts over `K`. -/
@[simp]
theorem subgroupEquivAlgEquiv_smul_ideal (H : Subgroup (L ≃ₐ[K] L)) (τ : ↥H) (Q : Ideal (𝓞 L)) :
    subgroupEquivAlgEquiv H τ • Q = (τ : L ≃ₐ[K] L) • Q := by
  rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def]
  refine congrArg (Ideal.map · Q) (RingHom.ext fun y ↦ NumberField.RingOfIntegers.ext ?_)
  exact coe_subgroupEquivAlgEquiv H τ (y : L)

end Subgroup

namespace NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]


/-- **A subgroup is the Galois group of the rings of integers over its fixed field.** This is
Mathlib's ring-of-integers instance applied to `IsGaloisGroup.fixedField`. Instance search does
not find it unaided: the action of `H` on `𝓞 L` restricted from `Gal(L/K)` and the one Mathlib's
instance builds from the action of `H` on `L` agree only after unfolding past instance
transparency. -/
instance isGaloisGroup_ringOfIntegers_fixedField [NumberField K] [NumberField L]
    (H : Subgroup (L ≃ₐ[K] L)) : IsGaloisGroup H (𝓞 ↥(fixedField H)) (𝓞 L) :=
  instIsGaloisGroupRingOfIntegersOfNumberField ↥(fixedField H) L H

end NumberField

namespace Ideal

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]


section FixedFieldSubgroups

variable [FiniteDimensional K L]

omit [NumberField L] in
/-- **The decomposition group over a fixed field corresponds to the intersection.**  For a subgroup
`H` of `Gal(L/K)` and `E = L ^ H`, the Galois correspondence `H ≃* Gal(L/E)` pulls the stabilizer
of `Q` in `Gal(L/E)` back to the intersection of `H` with the stabilizer of `Q` in `Gal(L/K)`,
read inside `H`. -/
@[simp]
theorem comap_stabilizer_fixedField_eq_subgroupOf (Q : Ideal (𝓞 L)) (H : Subgroup (L ≃ₐ[K] L)) :
    (MulAction.stabilizer (L ≃ₐ[↥(fixedField H)] L) Q).comap
        (subgroupEquivAlgEquiv H : ↥H →* (L ≃ₐ[↥(fixedField H)] L))
      = (MulAction.stabilizer (L ≃ₐ[K] L) Q).subgroupOf H := by
  ext τ
  simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
  exact Eq.congr_left (H.subgroupEquivAlgEquiv_smul_ideal τ Q)

omit [NumberField L] in
/-- A subgroup of `Gal(L / L ^ H)` whose pullback to `H` is `B.subgroupOf H` has as many elements as
`B ⊓ H`. -/
private theorem card_eq_card_inf_of_comap_eq (H : Subgroup (L ≃ₐ[K] L))
    {A : Subgroup (L ≃ₐ[↥(fixedField H)] L)} {B : Subgroup (L ≃ₐ[K] L)}
    (h : A.comap (subgroupEquivAlgEquiv H : ↥H →* (L ≃ₐ[↥(fixedField H)] L)) = B.subgroupOf H) :
    Nat.card A = Nat.card (B ⊓ H : Subgroup (L ≃ₐ[K] L)) := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : B ⊓ H ≤ H)).toEquiv,
    Subgroup.inf_subgroupOf_right, ← h, Subgroup.comap_equiv_eq_map_symm]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective _ _ (subgroupEquivAlgEquiv H).symm.injective).toEquiv

omit [NumberField L] in
/-- **The decomposition group over a fixed field has the size of the intersection.**  For a
subgroup `H` of `Gal(L/K)` and `E = L ^ H`, the stabilizer of `Q` in `Gal(L/E)` has as many
elements as the intersection of `H` with the stabilizer of `Q` in `Gal(L/K)`. -/
-- Deliberately not `@[simp]`: `MulAction.mem_stabilizer_iff` and `Nat.card_eq_fintype_card`
-- rewrite this left-hand side further, so it is not in `simp`-normal form and the rule would
-- never fire. The simp-NF linter rejects the attribute.
theorem card_stabilizer_fixedField_eq_card_inf (Q : Ideal (𝓞 L)) (H : Subgroup (L ≃ₐ[K] L)) :
    Nat.card (MulAction.stabilizer (L ≃ₐ[↥(fixedField H)] L) Q)
      = Nat.card ((MulAction.stabilizer (L ≃ₐ[K] L) Q ⊓ H : Subgroup (L ≃ₐ[K] L))) :=
  card_eq_card_inf_of_comap_eq H (comap_stabilizer_fixedField_eq_subgroupOf Q H)



end FixedFieldSubgroups

end Ideal
