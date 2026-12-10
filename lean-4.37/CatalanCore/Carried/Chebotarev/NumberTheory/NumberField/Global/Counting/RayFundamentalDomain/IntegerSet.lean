/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.Basic

set_option autoImplicit true

public section

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open TauCeti.NumberField.Units

open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The points of the ray fundamental domain of `𝔪` that are images of algebraic integers. -/
noncomputable def rayIntegerSet (𝔪 : Modulus K) : Set (mixedSpace K) :=
  rayFundamentalDomain 𝔪 ∩ mixedEmbedding.integerLattice K

/-- Membership in `rayIntegerSet`: a point of the ray fundamental domain that is the image of an
algebraic integer. -/
theorem mem_rayIntegerSet {𝔪 : Modulus K} {a : mixedSpace K} :
    a ∈ rayIntegerSet 𝔪 ↔
      a ∈ rayFundamentalDomain 𝔪 ∧ ∃ x : 𝓞 K, mixedEmbedding K x = a := by
  simp only [rayIntegerSet, Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range,
    AlgHom.toLinearMap_apply, RingHom.toIntAlgHom_coe, RingHom.coe_comp, Function.comp_apply]


/-- A point of `rayIntegerSet` is nonzero, since the ray fundamental domain has no point of
vanishing norm. -/
theorem ne_zero_of_mem_rayIntegerSet {𝔪 : Modulus K} (a : rayIntegerSet 𝔪) :
    (a : mixedSpace K) ≠ 0 := by
  intro h
  have hpos := norm_pos_of_mem_rayFundamentalDomain (mem_rayIntegerSet.mp a.prop).1
  rw [h] at hpos
  simp at hpos

/-- The unique algebraic integer a point of `rayIntegerSet 𝔪` is the image of, recorded as an
element of the nonzero divisors `(𝓞 K)⁰`. -/
noncomputable def preimageOfMemRayIntegerSet {𝔪 : Modulus K} (a : rayIntegerSet 𝔪) : (𝓞 K)⁰ :=
  ⟨(mem_rayIntegerSet.mp a.prop).2.choose, mem_nonZeroDivisors_of_ne_zero fun h ↦
    ne_zero_of_mem_rayIntegerSet a <| by
      simpa [h] using (mem_rayIntegerSet.mp a.prop).2.choose_spec.symm⟩

/-- The preimage map is a section of `mixedEmbedding`: embedding the integer it returns recovers
the point. -/
@[simp]
theorem mixedEmbedding_preimageOfMemRayIntegerSet {𝔪 : Modulus K} (a : rayIntegerSet 𝔪) :
    mixedEmbedding K (preimageOfMemRayIntegerSet a : 𝓞 K) = (a : mixedSpace K) := by
  rw [preimageOfMemRayIntegerSet, (mem_rayIntegerSet.mp a.prop).2.choose_spec]

/-- The preimage map is a retraction of `mixedEmbedding`: an integer whose image lies in the
carrier is returned unchanged. -/
theorem preimageOfMemRayIntegerSet_mixedEmbedding {𝔪 : Modulus K} {x : 𝓞 K}
    (hx : mixedEmbedding K (x : 𝓞 K) ∈ rayIntegerSet 𝔪) :
    preimageOfMemRayIntegerSet ⟨mixedEmbedding K (x : 𝓞 K), hx⟩ = x := by
  simp_rw [RingOfIntegers.ext_iff, ← (mixedEmbedding_injective K).eq_iff,
    mixedEmbedding_preimageOfMemRayIntegerSet]


/-- `rayIntegerSet 𝔪` is stable under the congruence roots of unity. -/
theorem unitsCongruenceTorsion_smul_mem_rayIntegerSet {𝔪 : Modulus K} {ζ : (𝓞 K)ˣ}
    (hζ : ζ ∈ unitsCongruenceTorsion 𝔪) {a : mixedSpace K} (ha : a ∈ rayIntegerSet 𝔪) :
    ζ • a ∈ rayIntegerSet 𝔪 := by
  obtain ⟨hdom, x, rfl⟩ := mem_rayIntegerSet.mp ha
  exact mem_rayIntegerSet.mpr
    ⟨(torsion_smul_mem_rayFundamentalDomain_iff (mem_unitsCongruenceTorsion.mp hζ).2
      (mem_unitsCongruenceTorsion.mp hζ).1).mpr hdom, ζ * x, by simp⟩

/-- The action of the congruence roots of unity on `rayIntegerSet 𝔪`. -/
@[simps]
noncomputable instance rayIntegerSetUnitsCongruenceTorsionSMul (𝔪 : Modulus K) :
    SMul (unitsCongruenceTorsion 𝔪) (rayIntegerSet 𝔪) where
  smul := fun ⟨ζ, hζ⟩ ⟨a, ha⟩ ↦ ⟨ζ • a, unitsCongruenceTorsion_smul_mem_rayIntegerSet hζ ha⟩

/-- The scalar action of the congruence roots of unity is a group action, which is what
`stabilizer_rayIntegerSet_eq_bot` below speaks about.  It is transported along the injection
into the mixed space, where the action laws are Mathlib's. -/
noncomputable instance (𝔪 : Modulus K) :
    MulAction (unitsCongruenceTorsion 𝔪) (rayIntegerSet 𝔪) :=
  Subtype.val_injective.mulAction Subtype.val fun ζ ↦
    rayIntegerSetUnitsCongruenceTorsionSMul_smul_coe 𝔪 ζ

/-- A congruence root of unity acts on `rayIntegerSet 𝔪` by multiplying the underlying algebraic
integer. -/
@[simp]
theorem preimageOfMemRayIntegerSet_smul {𝔪 : Modulus K} (ζ : unitsCongruenceTorsion 𝔪)
    (a : rayIntegerSet 𝔪) :
    (preimageOfMemRayIntegerSet (ζ • a) : 𝓞 K) =
      ((ζ : (𝓞 K)ˣ) : 𝓞 K) * preimageOfMemRayIntegerSet a := by
  refine RingOfIntegers.ext <| mixedEmbedding_injective K ?_
  simp [mixedEmbedding_preimageOfMemRayIntegerSet,
    rayIntegerSetUnitsCongruenceTorsionSMul_smul_coe, unitSMul_smul]

/-- **The action is free.**  A congruence root of unity fixing a point of `rayIntegerSet 𝔪` is
the identity, because the point is the image of a nonzero algebraic integer. -/
theorem stabilizer_rayIntegerSet_eq_bot {𝔪 : Modulus K} (a : rayIntegerSet 𝔪) :
    MulAction.stabilizer (unitsCongruenceTorsion 𝔪) a = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun ζ hζ ↦ ?_
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff,
    rayIntegerSetUnitsCongruenceTorsionSMul_smul_coe] at hζ
  rw [← mixedEmbedding_preimageOfMemRayIntegerSet a] at hζ
  exact OneMemClass.coe_eq_one.mp
    ((unitSMul_mixedEmbedding_eq_self_iff
      (RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.coe_ne_zero _))).mp hζ)

/-- **Freeness as a typeclass.**  Exposing `stabilizer_rayIntegerSet_eq_bot` as `IsCancelSMul`
lets the generic free-action and orbit-cardinality results apply to this action by instance
resolution, which is how the ray class count consumes it. -/
instance (𝔪 : Modulus K) : IsCancelSMul (unitsCongruenceTorsion 𝔪) (rayIntegerSet 𝔪) :=
  isCancelSMul_iff_stabilizer_eq_bot.mpr stabilizer_rayIntegerSet_eq_bot

end TauCeti.GlobalNumberFields
