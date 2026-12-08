/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Spheres and open subsets of closed balls

On a sphere of nonzero radius in a torsion-free seminormed additive group, a point and its
antipode are distinct. Their complements therefore cover the sphere. This cover is useful for
decomposing spheres into punctured spheres. Two points of a sphere centred at zero that are not
antipodal have nonzero sum (`TauCeti.coe_add_coe_ne_zero`).

An open subset of a closed ball contained in the corresponding open ball embeds openly into the
ambient space.

A map lifting every vector of norm less than `r` to a vector of norm less than `r` lifts each `y`
to a vector of norm less than `‖y‖ + ε` (`TauCeti.exists_apply_eq_norm_lt_add`).

Under an injective map, the image of `v` lies outside the image of the closed ball of radius `r`
centred at zero exactly when `r < ‖v‖`
(`Function.Injective.apply_notMem_image_closedBall_zero_iff`).

Translating by `-h` maps `{x | s < ‖x‖}` into `{x | r < ‖x‖}` whenever `r + ‖h‖ ≤ s`
(`TauCeti.image_sub_const_setOf_lt_norm_subset`).

A bijection of the closed unit ball preserving the unit sphere restricts to a bijection of the
unit sphere (`Equiv.restrictUnitSphere`).

An action by isometries fixing zero (`SMulZeroClass`) preserves every sphere centred at zero, so
it restricts to a scalar action on the sphere (`TauCeti.Sphere.instSMulOfIsIsometricSMul`),
continuous when the ambient action is and again by isometries, and the inclusion of the sphere is
equivariant (`TauCeti.Sphere.subtypeMulActionHom`). A monoid acting distributively
(`DistribMulAction`) by isometries acts on the sphere
(`TauCeti.Sphere.instMulActionOfIsIsometricSMul`). For instance, the unit circle acts in this way
on the spheres of a complex normed space.
-/

public section

open Metric Set Topology

namespace TauCeti

/-- The complements of two antipodal points cover any sphere of nonzero radius in a torsion-free
seminormed additive group. -/
lemma compl_singleton_union_compl_singleton_neg {E : Type*} [SeminormedAddCommGroup E]
    [IsAddTorsionFree E] {r : ℝ} (hr : r ≠ 0) (p : sphere (0 : E) r) :
    ({p}ᶜ ∪ {-p}ᶜ : Set (sphere (0 : E) r)) = Set.univ := by
  rw [← Set.compl_inter, Set.singleton_inter_of_notMem]
  · exact Set.compl_empty
  · intro h
    apply ne_zero_of_mem_sphere hr p
    apply self_eq_neg.mp
    simpa only [coe_neg_sphere] using congrArg Subtype.val h

section RestrictUnitSphere

variable {V : Type*} [SeminormedAddCommGroup V] (D : closedBall (0 : V) 1 ≃ closedBall (0 : V) 1)
  (hD : ∀ x, ‖(D x : V)‖ = 1 ↔ ‖(x : V)‖ = 1)
include hD

end RestrictUnitSphere

section IsometricSMul

/-! ### Isometric actions fixing zero act on spheres centred at zero -/

variable {M E : Type*} [SeminormedAddGroup E] {r : ℝ}

namespace Sphere

end Sphere

end IsometricSMul

end TauCeti
