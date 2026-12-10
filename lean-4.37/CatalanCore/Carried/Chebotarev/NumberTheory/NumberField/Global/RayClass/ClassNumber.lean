/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Exact
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Finite

set_option autoImplicit true

public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### The ray class number formula -/

/-- **The order of the kernel of `RayClassGroup 𝔪 → ClassGroup (𝓞 K)`.**  The kernel is the group of
residue units and sign patterns modulo the image of the integer units, and that image has order the
index of the units congruent to one. -/
theorem card_ker_rayClassToClassGroup_mul_index (𝔪 : Modulus K) :
    Nat.card (rayClassToClassGroup 𝔪).ker * (unitsCongruenceSubgroup 𝔪).index =
      Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ 𝔪.infinitePart.card := by
  -- The image of the units has order the index of its kernel, and the residue units and signs
  -- are counted by the index of the kernel of the (surjective) residue-and-sign presentation.
  have hunits : Nat.card (unitsResidueSignHom 𝔪).range = (unitsCongruenceSubgroup 𝔪).index := by
    rw [← Subgroup.index_ker, ker_unitsResidueSignHom]
  have hA : Nat.card ((𝓞 K ⧸ 𝔪.finitePart)ˣ × (𝔪.infinitePart → ℤˣ)) =
      Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ 𝔪.infinitePart.card := by
    rw [← relIndex_congruenceSubgroup, Subgroup.relIndex, ← ker_residueSignHom, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (residueSignHom_surjective 𝔪), Subgroup.card_top]
  rw [← range_residueSignRayClass, ← hunits, ← hA, ← (residueSignRayClass 𝔪).ker.card_mul_index,
    Subgroup.index_ker, ker_residueSignRayClass, mul_comm]

/-- **The ray class number formula.**  The order of the ray class group, times the index of the
units congruent to one modulo `𝔪`, is the class number times the number of residue units modulo the
finite part times two for each real place of the infinite part. -/
theorem card_rayClassGroup_mul_index (𝔪 : Modulus K) :
    Nat.card (RayClassGroup 𝔪) * (unitsCongruenceSubgroup 𝔪).index =
      Nat.card (ClassGroup (𝓞 K)) *
        (Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ 𝔪.infinitePart.card) := by
  rw [← card_ker_rayClassToClassGroup_mul_index, ← (rayClassToClassGroup 𝔪).ker.card_mul_index,
    Subgroup.index_ker, MonoidHom.range_eq_top.mpr (rayClassToClassGroup_surjective 𝔪),
    Subgroup.card_top]
  ring






end TauCeti.GlobalNumberFields
