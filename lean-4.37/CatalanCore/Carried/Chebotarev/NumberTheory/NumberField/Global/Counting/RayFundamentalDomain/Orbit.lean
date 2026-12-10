/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.IntegerSet

set_option autoImplicit true

public section

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **The orbit relation, for any two points of the domain.**  A congruence unit carrying one
point of `rayFundamentalDomain 𝔪` to another is automatically a root of unity, so the two
subgroups have the same orbits on the domain.  Only membership of the domain is needed; the
points need not be images of algebraic integers. -/
theorem exists_mem_unitsCongruenceTorsion_smul_iff {𝔪 : Modulus K} {a b : mixedSpace K}
    (ha : a ∈ rayFundamentalDomain 𝔪) (hb : b ∈ rayFundamentalDomain 𝔪) :
    (∃ ζ ∈ unitsCongruenceTorsion 𝔪, ζ • a = b) ↔
      ∃ u ∈ unitsCongruenceSubgroup 𝔪, u • a = b := by
  refine ⟨fun ⟨ζ, hζ, h⟩ ↦ ⟨ζ, (mem_unitsCongruenceTorsion.mp hζ).1, h⟩, fun ⟨u, hu, hsmul⟩ ↦ ?_⟩
  -- the unit is constrained only by a congruence; membership of both points in the domain is
  -- what upgrades it to a root of unity
  exact ⟨u, mem_unitsCongruenceTorsion.mpr ⟨hu,
    (unitsCongruenceSubgroup_smul_mem_rayFundamentalDomain_iff_mem_torsion ha hu).mp
      (hsmul ▸ hb)⟩, hsmul⟩

/-- **The orbit relation on the ray integer set.**  Two points of `rayIntegerSet 𝔪` lie in one
orbit of the congruence roots of unity exactly when some unit congruent to one modulo `𝔪` carries
one to the other in the mixed space.  Since `mixedEmbedding` is injective and multiplicative, that
is the same as their algebraic integers differing by such a unit, which is the form the ray class
count consumes. -/
theorem exists_unitsCongruenceTorsion_smul_iff {𝔪 : Modulus K} (a b : rayIntegerSet 𝔪) :
    (∃ ζ : unitsCongruenceTorsion 𝔪, ζ • a = b) ↔
      ∃ u ∈ unitsCongruenceSubgroup 𝔪, u • (a : mixedSpace K) = (b : mixedSpace K) := by
  rw [← exists_mem_unitsCongruenceTorsion_smul_iff (mem_rayIntegerSet.mp a.prop).1
    (mem_rayIntegerSet.mp b.prop).1]
  exact ⟨fun ⟨⟨ζ, hζ⟩, h⟩ ↦ ⟨ζ, hζ, by simpa using congrArg Subtype.val h⟩,
    fun ⟨ζ, hζ, h⟩ ↦ ⟨⟨ζ, hζ⟩, Subtype.ext (by simpa using h)⟩⟩

end TauCeti.GlobalNumberFields
