/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import CatalanCore.Carried.Chebotarev.Algebra.Group.Subgroup.ZPowers
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

set_option autoImplicit true

public section

open IntermediateField

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]



/-- An intermediate field is the fixed field of its fixers whenever the extension above it
is Galois. No Galois or algebraicity assumption on the original base is needed. -/
theorem fixedField_fixingSubgroup (E : IntermediateField K M) [IsGalois E M] :
    fixedField E.fixingSubgroup = E := by
  apply le_antisymm
  · intro x hx
    rw [mem_fixedField_iff] at hx
    have hfixed (σ : M ≃ₐ[E] M) : σ x = x := by
      simpa only [coe_fixingSubgroupEquiv_symm_apply] using
        hx _ (E.fixingSubgroupEquiv.symm σ).property
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) x).mpr hfixed
    exact y.property
  · exact (le_fixedField_iff_le_fixingSubgroup _ _).mpr le_rfl

/-- **A finite group of automorphisms is the whole fixing subgroup of its fixed field.** Every
`K`-automorphism of `M` that fixes `M ^ H` pointwise already lies in `H`.

Mathlib's `IntermediateField.fixingSubgroup_fixedField` is the same conclusion under
`[FiniteDimensional K M]`, which is the stronger hypothesis: a finite-dimensional `M / K` has a
finite automorphism group, so every subgroup of it is finite. Finiteness of `H` is what an
infinite extension `M / K` can still supply. -/
theorem fixingSubgroup_fixedField_of_finite (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    fixingSubgroup (fixedField H) = H := by
  refine le_antisymm (fun σ hσ ↦ ?_) ((le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl)
  rw [mem_fixingSubgroup_iff] at hσ
  obtain ⟨g, hg⟩ := FixedPoints.toAlgAut_surjective H M
    (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x ↦ hσ x x.property)
  have hgσ : (g : M ≃ₐ[K] M) = σ := AlgEquiv.ext fun z ↦ congrArg (fun τ ↦ τ z) hg
  exact hgσ ▸ g.property

/-- **Artin's theorem**: `M` is finite over the field fixed by a finite group of automorphisms.

Mathlib has this for `FixedPoints.subfield H M`; the fixed field of the Galois correspondence is
the same subfield, and this is the instance on that form, with no hypothesis on `M / K`. -/
instance finiteDimensional_fixedField (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    FiniteDimensional (fixedField H) M :=
  have := Fintype.ofFinite H
  inferInstanceAs (FiniteDimensional (FixedPoints.subfield H M) M)

/-- **Artin's theorem**: `M` is Galois over the field fixed by a finite group of automorphisms,
Mathlib's `IsGalois.of_fixed_field` on the fixed field of the Galois correspondence. -/
instance isGalois_fixedField (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    IsGalois (fixedField H) M :=
  IsGalois.of_fixed_field M H






end IntermediateField

namespace Subgroup

variable {K M : Type*} [Field K] [Field M] [Algebra K M]





/-- **A trivial meet of subgroups is a full join of fields.** For a finite subgroup `H`,
`M ^ H` and `E` generate `M` exactly when `H ⊓ Gal(M/E)` is trivial. The ambient extension
`M / K` need not be finite or Galois. -/
theorem fixedField_sup_eq_top_iff (H : Subgroup (M ≃ₐ[K] M)) [Finite H]
    (E : IntermediateField K M) :
    fixedField H ⊔ E = ⊤ ↔ H ⊓ E.fixingSubgroup = ⊥ := by
  let F := fixedField H ⊔ E
  let := (IntermediateField.inclusion (le_sup_left : fixedField H ≤ F)).toAlgebra
  have : IsScalarTower (fixedField H) F M := .of_algebraMap_eq' rfl
  have : IsGalois F M := IsGalois.tower_top_of_isGalois (fixedField H) F M
  constructor
  · intro h
    have := congrArg IntermediateField.fixingSubgroup h
    rwa [fixingSubgroup_sup, fixingSubgroup_fixedField_of_finite, fixingSubgroup_top] at this
  · intro h
    have hbot : F.fixingSubgroup = ⊥ := by
      rw [fixingSubgroup_sup, fixingSubgroup_fixedField_of_finite, h]
    have := congrArg fixedField hbot
    rwa [fixedField_fixingSubgroup, fixedField_bot] at this

end Subgroup

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]







/-- **An intermediate field over which `M` is finite has a finite fixing subgroup**, being a copy
of the automorphism group of the finite extension `M / E`. -/
instance finite_fixingSubgroup (E : IntermediateField K M) [FiniteDimensional E M] :
    Finite (fixingSubgroup E) :=
  .of_equiv _ (fixingSubgroupEquiv E).symm.toEquiv









section Restriction

variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω] [IsScalarTower k L Ω]


end Restriction

end IntermediateField

namespace Subgroup

variable {K M : Type*} [Field K] [Field M] [Algebra K M]



end Subgroup

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]





end IntermediateField

namespace FixedPoints


end FixedPoints

namespace Algebra.IsAlgebraic


end Algebra.IsAlgebraic

namespace AlgEquiv

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The automorphism of `M` over `M ^ ⟨σ⟩` given by `σ`.** Acting through `⟨σ⟩` fixes
`M ^ ⟨σ⟩` pointwise, so `σ` is an automorphism over that field; this is that automorphism, and
nothing more. It is `σ` rebundled over a smaller base, so the name says only that.

Named rather than inlined so that consumers have a term to talk about: a fibre count needs the
relative Frobenius exhibited as a specific power of a specific generator, and `IsCyclic` supplies
only an anonymous one. Use `toFixedFieldAlgEquiv_apply` to compute with it. That it *generates* is
`zpowers_toFixedFieldAlgEquiv_eq_top`, a separate statement, and it is the only one that needs
`⟨σ⟩` to be finite. -/
def toFixedFieldAlgEquiv (σ : M ≃ₐ[K] M) :
    M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M :=
  MulSemiringAction.toAlgAut (Subgroup.zpowers σ)
    (FixedPoints.subfield (Subgroup.zpowers σ) M) M ⟨σ, Subgroup.mem_zpowers σ⟩

/-- **The rebundled automorphism acts as `σ`.** This is what makes `toFixedFieldAlgEquiv σ`
usable: it is a different bundling of the same underlying map, over the fixed field rather than
over `K`. It says nothing about generation, which needs `⟨σ⟩` finite and is
`zpowers_toFixedFieldAlgEquiv_eq_top`. -/
@[simp]
theorem toFixedFieldAlgEquiv_apply (σ : M ≃ₐ[K] M) (x : M) :
    toFixedFieldAlgEquiv σ x = σ x :=
  (rfl)

/-- **Restricting scalars undoes the rebundling.** Read back over `K`, `σ.toFixedFieldAlgEquiv`
is `σ` itself — the elimination rule matching `toFixedFieldAlgEquiv_apply`, in bundled form, which
is what a tower argument needs when it must produce an equation between automorphisms rather than
between their values. -/
@[simp]
theorem restrictScalars_toFixedFieldAlgEquiv (σ : M ≃ₐ[K] M) :
    restrictScalars K σ.toFixedFieldAlgEquiv = σ :=
  ext fun x ↦ toFixedFieldAlgEquiv_apply σ x

/-- **And, for finite `⟨σ⟩`, it generates.** The automorphisms of `M` fixing `M ^ ⟨σ⟩` are exactly
the powers of `σ.toFixedFieldAlgEquiv`.

Together with `FixedPoints.isCyclic_algEquiv`, applied to the action of `⟨σ⟩` on `M`, this is the
cyclic picture of `M / M ^ ⟨σ⟩` with a named generator; neither statement asks `M / K` to be
finite or Galois. -/
@[simp]
theorem zpowers_toFixedFieldAlgEquiv_eq_top (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)] :
    Subgroup.zpowers (toFixedFieldAlgEquiv σ) = ⊤ := by
  -- Generation is a statement about the `MulEquiv`, so it is proved for `toAlgAutMulEquiv` and
  -- then transported to `toFixedFieldAlgEquiv` by `exact`, which works up to definitional equality:
  -- `toAlgAutMulEquiv` is `MulEquiv.ofBijective` of the very `toAlgAut` the definition uses. It
  -- cannot be done by rewriting with `toFixedFieldAlgEquiv` instead, because that term lives over
  -- `FixedPoints.subfield`, defeq to `IntermediateField.fixedField` but not syntactically equal,
  -- so `rw` produces a type-incorrect goal.
  --
  -- Within the `have`, `MonoidHom.map_zpowers` is about a `MonoidHom`, so the `MulEquiv`
  -- application is restated through `MulEquiv.coe_toMonoidHom` rather than by unfolding the
  -- coercion. The image of `⊤` is then `Subgroup.map_equiv_top`, which `simp` reaches through
  -- `MulEquiv.toMonoidHom_eq_coe`.
  have h : Subgroup.zpowers (FixedPoints.toAlgAutMulEquiv (Subgroup.zpowers σ) M
      ⟨σ, Subgroup.mem_zpowers σ⟩) = ⊤ := by
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers, Subgroup.zpowers_mk_self_eq_top]
    simp
  exact h

/-- **The automorphism group of `M` over `M ^ ⟨σ⟩` has order `orderOf σ`.** The automorphisms of
`M` fixing the field cut out by `⟨σ⟩` number exactly the order of `σ`.

`M / K` is asked to be neither finite nor Galois, so this applies to an automorphism of an
arbitrary extension; when `σ` has infinite order both sides are `0`, the group being infinite. -/
-- Not a `simp` lemma: `simpNF` rejects it. Normalising the left-hand side sends `simp` after
-- `Fintype Gal(M/M ^ ⟨σ⟩)`, and without a `Finite (Subgroup.zpowers σ)` instance that instance
-- search exhausts its heartbeat budget instead of failing, so the lemma could never fire.
theorem card_algEquiv_fixedField_zpowers (σ : M ≃ₐ[K] M) :
    Nat.card (M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M) = orderOf σ := by
  have horder : orderOf (toFixedFieldAlgEquiv σ) = orderOf σ := by
    rw [← orderOf_injective (restrictScalarsHom K)
      (restrictScalarsHom_injective K) (toFixedFieldAlgEquiv σ),
      restrictScalarsHom_apply, restrictScalars_toFixedFieldAlgEquiv]
  by_cases hfin : Finite (Subgroup.zpowers σ)
  · rw [← Subgroup.card_top (G := M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M),
      ← zpowers_toFixedFieldAlgEquiv_eq_top σ, Nat.card_zpowers, horder]
  · have hσ : orderOf σ = 0 := by
      rw [orderOf_eq_zero_iff, ← finite_zpowers]
      exact hfin
    rw [hσ]
    simpa only [horder, hσ, zero_dvd_iff] using orderOf_dvd_natCard (toFixedFieldAlgEquiv σ)

/-- Every automorphism of `M` over `M ^ ⟨σ⟩` commutes with every other when `⟨σ⟩` is finite.
Neither finiteness nor Galoisness of `M / K` is required. -/
theorem fixedField_zpowers_mul_comm (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)]
    (a b : M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) : a * b = b * a :=
  have : IsCyclic (M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, σ.zpowers_toFixedFieldAlgEquiv_eq_top⟩
  IsCyclic.commGroup.mul_comm a b

/-- Read over `K`, an automorphism of `M` over `M ^ ⟨σ⟩` is a power of `σ` when `⟨σ⟩` is finite.
Neither finiteness nor Galoisness of `M / K` is required. -/
theorem restrictScalars_mem_zpowers (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)]
    (τ : M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) :
    restrictScalars K τ ∈ Subgroup.zpowers σ := by
  refine (IntermediateField.fixingSubgroup_fixedField_of_finite (Subgroup.zpowers σ)).le ?_
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact τ.commutes ⟨x, hx⟩



end AlgEquiv

namespace TauCeti










end TauCeti
