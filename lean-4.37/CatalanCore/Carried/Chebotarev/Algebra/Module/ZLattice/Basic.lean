/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic

set_option autoImplicit true

public section

open MeasureTheory Module Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The fundamental domain of a basis is convex: it is cut out by the conditions
`b.repr x i ∈ [0, 1)`, one convex condition per coordinate. -/
theorem _root_.ZSpan.convex_fundamentalDomain (β : Basis ι ℝ E) :
    Convex ℝ (ZSpan.fundamentalDomain β) := by
  intro x hx y hy a t ha ht hat
  rw [ZSpan.mem_fundamentalDomain] at hx hy ⊢
  intro i
  simpa using convex_Ico (0 : ℝ) 1 (hx i) (hy i) ha ht hat

/-- Two vectors in the integer span that translate the same point into the fundamental domain
in subtraction form are equal. -/
theorem _root_.ZSpan.eq_of_sub_mem_fundamentalDomain (β : Basis ι ℝ E)
    {x w₁ w₂ : E} (hw₁ : w₁ ∈ Submodule.span ℤ (Set.range β))
    (hw₂ : w₂ ∈ Submodule.span ℤ (Set.range β))
    (h₁ : x - w₁ ∈ ZSpan.fundamentalDomain β)
    (h₂ : x - w₂ ∈ ZSpan.fundamentalDomain β) : w₁ = w₂ := by
  refine β.repr.injective (Finsupp.ext fun i ↦ ?_)
  obtain ⟨a, ha⟩ := (β.mem_span_iff_repr_mem ℤ _).1 hw₁ i
  obtain ⟨b, hb⟩ := (β.mem_span_iff_repr_mem ℤ _).1 hw₂ i
  have h₁i := (ZSpan.mem_fundamentalDomain β).1 h₁ i
  have h₂i := (ZSpan.mem_fundamentalDomain β).1 h₂ i
  simp only [map_sub, Finsupp.sub_apply, ← ha, ← hb, eq_intCast, Set.mem_Ico] at h₁i h₂i ⊢
  have h₃ : (a : ℝ) < b + 1 := by linarith [h₁i.1, h₁i.2, h₂i.1, h₂i.2]
  have h₄ : (b : ℝ) < a + 1 := by linarith [h₁i.1, h₁i.2, h₂i.1, h₂i.2]
  have h₅ : a < b + 1 := by exact_mod_cast h₃
  have h₆ : b < a + 1 := by exact_mod_cast h₄
  rw [show a = b by omega]







end TauCeti

universe u

namespace ZLattice


/-- The restriction `L ∩ V` of a discrete subgroup `L` to a subspace `V`, viewed as a subgroup of
`V`, is discrete. -/
instance instDiscreteTopologyComapSubtype {K : Type*} [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L]
    (V : Submodule K E) : DiscreteTopology (ZLattice.comap K L V.subtype) :=
  comap_discreteTopology K L continuous_subtypeVal V.injective_subtype

/-- A discrete subgroup `L` is a full lattice in its `K`-span: viewed as a subgroup of
`span K L`, it spans that space. -/
instance instIsZLatticeComapSpanSubtype {K : Type*} [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L] :
    IsZLattice K (ZLattice.comap K L (Submodule.span K (L : Set E)).subtype) :=
  ⟨by rw [ZLattice.coe_comap]; exact Submodule.span_span_coe_preimage⟩

section LinearIsometryEquiv

variable {K : Type*} [NormedField K] {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F] (L : Submodule ℤ E) [DiscreteTopology L]
  (e : F ≃ₗᵢ[K] E)

-- Mathlib states these instances for the map underlying a continuous linear equivalence; the
-- map underlying a linear isometry equivalence is the same by definition, but instance search
-- does not see through `LinearIsometryEquiv.toContinuousLinearEquiv`.
/-- The pull-back of a discrete subgroup along a linear isometry equivalence is discrete. -/
instance instDiscreteTopologyComapLinearIsometryEquiv :
    DiscreteTopology (ZLattice.comap K L e.toLinearEquiv.toLinearMap) :=
  inferInstanceAs (DiscreteTopology (ZLattice.comap K L e.toContinuousLinearEquiv.toLinearMap))

/-- The pull-back of a full lattice along a linear isometry equivalence is a full lattice. -/
instance instIsZLatticeComapLinearIsometryEquiv [IsZLattice K L] :
    IsZLattice K (ZLattice.comap K L e.toLinearEquiv.toLinearMap) :=
  inferInstanceAs (IsZLattice K (ZLattice.comap K L e.toContinuousLinearEquiv.toLinearMap))

end LinearIsometryEquiv

/-- Precomposing a linear map with a linear equivalence leaves its range unchanged, hence preserves
discreteness of the range. -/
instance instDiscreteTopologyRangeCompEquiv {R Λ Λ' E : Type*} [Semiring R]
    [AddCommMonoid Λ] [AddCommMonoid Λ'] [AddCommMonoid E]
    [Module R Λ] [Module R Λ'] [Module R E] [TopologicalSpace E]
    (f : Λ →ₗ[R] E) (α : Λ' ≃ₗ[R] Λ) [DiscreteTopology (LinearMap.range f)] :
    DiscreteTopology (LinearMap.range (f.comp α.toLinearMap)) :=
  α.range_comp f ▸ inferInstance

/-- Precomposing a `ℤ`-linear map with a `ℤ`-linear equivalence leaves its range unchanged, hence
preserves `IsZLattice`. -/
instance instIsZLatticeRangeCompEquiv {K Λ Λ' E : Type*} [NormedField K]
    [AddCommMonoid Λ] [AddCommMonoid Λ'] [Module ℤ Λ] [Module ℤ Λ']
    [NormedAddCommGroup E] [NormedSpace K E]
    (f : Λ →ₗ[ℤ] E) (α : Λ' ≃ₗ[ℤ] Λ) [DiscreteTopology (LinearMap.range f)]
    [IsZLattice K (LinearMap.range f)] :
    IsZLattice K (LinearMap.range (f.comp α.toLinearMap)) where
  span_top := by rw [α.range_comp f]; exact IsZLattice.span_top



/-- The `ℤ`-span of a single vector in a real normed space has the discrete topology. -/
instance instDiscreteTopologySpanSingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : DiscreteTopology (Submodule.span ℤ {v}) :=
  let _ : NormedSpace ℚ E := NormedSpace.restrictScalars ℚ ℝ E
  DiscreteTopology.of_subset (NormedSpace.discreteTopology_zmultiples v)
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples v).le




variable (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [HasSolidNorm K]
  [FloorRing K] {E : Type u} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
  [ProperSpace E]



end ZLattice
