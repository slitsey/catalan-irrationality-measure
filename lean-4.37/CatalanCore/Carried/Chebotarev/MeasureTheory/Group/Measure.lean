/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import CatalanCore.Carried.Chebotarev.MeasureTheory.Group.Arithmetic

set_option autoImplicit true

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]

/-- The union of finitely many pairwise disjoint translates of a measurable set has measure equal
to the number of translates times the measure of the set. -/
theorem _root_.MeasureTheory.Measure.measure_biUnion_sub_mem
    (mu : Measure E) [mu.IsAddRightInvariant]
    {G F : Set E} (hFm : MeasurableSet F)
    (hdisj : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ →
      Disjoint {y : E | y - w₁ ∈ F} {y : E | y - w₂ ∈ F})
    {T : Finset E} (hT : ↑T ⊆ G) :
    mu (⋃ w ∈ T, {y : E | y - w ∈ F}) = T.card * mu F := by
  rw [measure_biUnion_finset (fun w₁ h₁ w₂ h₂ h ↦ hdisj w₁ (hT h₁) w₂ (hT h₂) h)
    fun w _ ↦ by
      have h : {y : E | y - w ∈ F} = (fun y : E ↦ y + -w) ⁻¹' F := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
      rw [h]
      exact measurableSet_preimage (measurable_id.add_const (-w)) hFm]
  have htranslate (w : E) : mu {y : E | y - w ∈ F} = mu F := by
    have h : {y : E | y - w ∈ F} = (fun y : E ↦ y + -w) ⁻¹' F := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
    rw [h, measure_preimage_add_right]
  simp_rw [htranslate]
  simp


end TauCeti

namespace MeasureTheory.Measure

/-- **The pullback of a left-invariant measure along a group homomorphism is left-invariant**,
without any measurability assumption on the homomorphism: if the pullback is undefined, it is the
zero measure. -/
@[to_additive /-- **The pullback of a left-invariant measure along an additive group homomorphism
is left-invariant**, without any measurability assumption on the homomorphism: if the pullback is
undefined, it is the zero measure. -/]
theorem isMulLeftInvariant_comap {G H F : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [Group H] [MeasurableSpace H] [MeasurableMul H] [FunLike F G H] [MonoidHomClass F G H]
    (μ : Measure H) [μ.IsMulLeftInvariant] (f : F) : (μ.comap f).IsMulLeftInvariant := by
  -- Adapted from Mathlib's `Measure.IsMulLeftInvariant.comap` (the image/preimage identity and
  -- the invariance computation); the new case is the undefined pullback, which is the zero
  -- measure and so trivially invariant.
  refine ⟨fun h ↦ ?_⟩
  by_cases hc : Function.Injective f ∧ ∀ s, MeasurableSet s → NullMeasurableSet (f '' s) μ
  · ext s hs
    rw [Measure.map_apply (by fun_prop) hs,
      Measure.comap_apply₀ _ _ hc.1 hc.2 (hs.preimage (by fun_prop)).nullMeasurableSet,
      Measure.comap_apply₀ _ _ hc.1 hc.2 hs.nullMeasurableSet]
    have himg : f '' ((h * ·) ⁻¹' s) = (f h * ·) ⁻¹' (f '' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨h * y, hy, by simp⟩
      · rintro ⟨y, hy, hyx⟩
        exact ⟨h⁻¹ * y, by simpa using hy, by simp [hyx]⟩
    rw [himg, measure_preimage_mul]
  · rw [Measure.comap_undef hc, Measure.map_zero]

/-- **The pullback of a right-invariant measure along a group homomorphism is right-invariant**,
without any measurability assumption on the homomorphism: if the pullback is undefined, it is the
zero measure. -/
@[to_additive /-- **The pullback of a right-invariant measure along an additive group homomorphism
is right-invariant**, without any measurability assumption on the homomorphism: if the pullback is
undefined, it is the zero measure. -/]
theorem isMulRightInvariant_comap {G H F : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [Group H] [MeasurableSpace H] [MeasurableMul H] [FunLike F G H] [MonoidHomClass F G H]
    (μ : Measure H) [μ.IsMulRightInvariant] (f : F) : (μ.comap f).IsMulRightInvariant := by
  -- Adapted from Mathlib's `Measure.IsMulRightInvariant.comap`, as for
  -- `isMulLeftInvariant_comap` above.
  refine ⟨fun h ↦ ?_⟩
  by_cases hc : Function.Injective f ∧ ∀ s, MeasurableSet s → NullMeasurableSet (f '' s) μ
  · ext s hs
    rw [Measure.map_apply (by fun_prop) hs,
      Measure.comap_apply₀ _ _ hc.1 hc.2 (hs.preimage (by fun_prop)).nullMeasurableSet,
      Measure.comap_apply₀ _ _ hc.1 hc.2 hs.nullMeasurableSet]
    have himg : f '' ((· * h) ⁻¹' s) = (· * f h) ⁻¹' (f '' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y * h, hy, by simp⟩
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y * h⁻¹, by simpa using hy, by simp [hyx]⟩
    rw [himg, measure_preimage_mul_right]
  · rw [Measure.comap_undef hc, Measure.map_zero]

/-- **The pullback of a left-invariant measure to a subgroup is left-invariant**, without any
measurability assumption on the subgroup. -/
@[to_additive /-- **The pullback of a left-invariant measure to an additive subgroup is
left-invariant**, without any measurability assumption on the subgroup. -/]
instance isMulLeftInvariant_comap_subtype {G S : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [SetLike S G] [SubgroupClass S G] (H : S) (μ : Measure G)
    [μ.IsMulLeftInvariant] : (μ.comap ((↑) : H → G)).IsMulLeftInvariant :=
  isMulLeftInvariant_comap μ (SubgroupClass.subtype H)

/-- **The pullback of a right-invariant measure to a subgroup is right-invariant**, without any
measurability assumption on the subgroup. -/
@[to_additive /-- **The pullback of a right-invariant measure to an additive subgroup is
right-invariant**, without any measurability assumption on the subgroup. -/]
instance isMulRightInvariant_comap_subtype {G S : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [SetLike S G] [SubgroupClass S G] (H : S) (μ : Measure G)
    [μ.IsMulRightInvariant] : (μ.comap ((↑) : H → G)).IsMulRightInvariant :=
  isMulRightInvariant_comap μ (SubgroupClass.subtype H)

/-- **The product volume of left-invariant measure spaces is left-invariant**: the `volume`
form of Mathlib's `Measure.prod.instIsMulLeftInvariant`, which instance search does not find
through the definition of `volume` on a product. -/
@[to_additive /-- **The product volume of additively left-invariant measure spaces is
left-invariant**, for instance Lebesgue measure on `ℝ × ℝ`: the `volume` form of Mathlib's
`Measure.prod.instIsAddLeftInvariant`. -/]
instance isMulLeftInvariant_volume_prod {G H : Type*} [Mul G] [MeasureSpace G] [MeasurableMul G]
    [(volume : Measure G).IsMulLeftInvariant] [Mul H] [MeasureSpace H] [MeasurableMul H]
    [(volume : Measure H).IsMulLeftInvariant] [SFinite (volume : Measure H)] :
    (volume : Measure (G × H)).IsMulLeftInvariant :=
  prod.instIsMulLeftInvariant

/-- **The product volume of right-invariant measure spaces is right-invariant**: the `volume`
form of Mathlib's `Measure.prod.instIsMulRightInvariant`, which instance search does not find
through the definition of `volume` on a product. -/
@[to_additive /-- **The product volume of additively right-invariant measure spaces is
right-invariant**, for instance Lebesgue measure on `ℝ × ℝ`: the `volume` form of Mathlib's
`Measure.prod.instIsAddRightInvariant`. -/]
instance isMulRightInvariant_volume_prod {G H : Type*} [Mul G] [MeasureSpace G] [MeasurableMul G]
    [(volume : Measure G).IsMulRightInvariant] [Mul H] [MeasureSpace H] [MeasurableMul H]
    [(volume : Measure H).IsMulRightInvariant] [SFinite (volume : Measure H)] :
    (volume : Measure (G × H)).IsMulRightInvariant :=
  prod.instIsMulRightInvariant

/-- The inverse of a probability measure is a probability measure. -/
@[to_additive /-- The negation of a probability measure is a probability measure. -/]
instance isProbabilityMeasure_inv {G : Type*} [MeasurableSpace G] [Inv G] (μ : Measure G)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure μ.inv := by
  rw [inv_def]
  infer_instance



section InvolutiveInv

variable {G : Type*} [MeasurableSpace G] [InvolutiveInv G] [MeasurableInv G] {μ : Measure G}



end InvolutiveInv

end MeasureTheory.Measure

namespace MeasureTheory


end MeasureTheory

section MulSdiff



end MulSdiff

section LocallyCompact

open Filter Function

open scoped Topology


end LocallyCompact
