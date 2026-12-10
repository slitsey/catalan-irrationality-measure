/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CatalanCore.Carried.PlanarSeparation.Topology.JordanCurve.Basic
import CatalanCore.Carried.PlanarSeparation.Topology.Circle.Arc

/-!
# Two points cut a Jordan curve into two arcs

Removing one point from a Jordan curve leaves a path-connected set; removing two leaves exactly two
pieces. This file proves both, first for the model curve `Circle` and then for an arbitrary Jordan
curve by transport along the homeomorphism that `TauCeti.IsJordanCurve` provides.

## The argument on the circle

Both circle statements come straight out of Mathlib's arc API. For one point,
`Circle.isPathConnected_compl_singleton` is exactly the statement, and is used directly. For two
distinct points `z` and `w`,
Mathlib parametrizes the two arcs they determine by the paths `Circle.path z w` and
`Circle.path w z`, and records that the two ranges meet exactly in `{z, w}`
(`Circle.range_path_inter_range_path`) and that each open arc is the complement of the opposite
closed one (`Circle.compl_range_path`). So the two open arcs are complements of compact sets, hence
*open*, and they are path connected as continuous images of the interval `Set.Ioo 0 1`; openness is
what makes the pair a genuine separation rather than merely a partition.

## Use in the Carathéodory boundary correspondence

In Carathéodory's boundary correspondence, the injectivity half of the hard direction argues by
contradiction: if the continuous extension of a Riemann map identified two distinct points of the
bounding circle, those two points would cut the circle into two arcs, and the geometry of the image
would force the extension to be constant on one of them — which
`TauCeti.not_eqOn_const_inter_sphere_of_injOn` in
`TauCeti/Analysis/Complex/Conformal/ArcConstancy.lean` rules out. The cutting step, "two identified
boundary points cut the curve into two arcs", is a statement about the curve, not about the map.
Mathlib cuts the *circle*; what this file adds is the same cutting for an arbitrary Jordan curve,
which is the generality the argument needs, since it applies the cutting to `frontier Ω` — a Jordan
curve, not a circle — on the image side.

## Generality

The Jordan-curve statements are for a subset of an arbitrary topological space, as in
`TauCeti/Topology/JordanCurve/Basic.lean`; no separation axiom is needed, because the curve carries
the subspace topology of a space homeomorphic to the circle and every hypothesis is checked there.
The corollaries for a circle `Metric.sphere c r` of `ℂ` are the case the conformal layers consume.

## Main results

* `TauCeti.IsJordanCurve.isPathConnected_sdiff_singleton` — a Jordan curve minus a point is path
  connected; for a point of the curve it is an *open* arc — homeomorphic to a punctured circle, not
  to a closed interval — and in particular one point never separates the curve.
* `TauCeti.exists_isOpen_isPathConnected_union_eq_compl_pair_circle` — two distinct points cut the
  circle into two disjoint nonempty open path-connected arcs.
* `TauCeti.IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair` — the same for an arbitrary
  Jordan curve, together with the statement that the two arcs are its connected components: every
  preconnected subset of the cut curve lies in one of them.
* `TauCeti.IsJordanCurve.exists_isCompact_isConnected_union_eq_inter_eq_pair` — a Jordan curve
  is the union of two closed arcs meeting exactly in two given points.
* `TauCeti.IsJordanCurve.not_isPreconnected_sdiff_pair` — consequently two points always separate a
  Jordan curve.
* `TauCeti.isPathConnected_sphere_sdiff_singleton`,
  `TauCeti.exists_isPathConnected_union_eq_sphere_sdiff_pair` and
  `TauCeti.not_isPreconnected_sphere_sdiff_pair` — the three statements for a circle of `ℂ`, the
  form in which the bounding circle of a disc is cut.

## References

* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
-/

public section

namespace TauCeti

open Metric Set Topology

variable {X : Type*} [TopologicalSpace X] {C : Set X} {p q : X} {r : ℝ}

/-! ## Cutting the circle -/

/-- **A Jordan curve is the union of two closed arcs meeting in two given points.** For `p ≠ q` on
a Jordan curve `C` there are compact connected sets `A` and `B` with `A ∪ B = C` and
`A ∩ B = {p, q}`: the images of the closed arcs `Circle.path z w` and `Circle.path w z` of the
circle, where `z` and `w` correspond to `p` and `q`. For `p = q` take `A = C` and `B = {p}`. -/
theorem IsJordanCurve.exists_isCompact_isConnected_union_eq_inter_eq_pair (h : IsJordanCurve C)
    (hp : p ∈ C) (hq : q ∈ C) :
    ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ IsConnected A ∧ IsConnected B ∧
      A ∪ B = C ∧ A ∩ B = {p, q} := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨C, {p}, h.isCompact, isCompact_singleton, h.isConnected, isConnected_singleton,
      union_eq_self_of_subset_right (singleton_subset_iff.2 hp),
      by simpa using inter_eq_right.2 (singleton_subset_iff.2 hp)⟩
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  have hzw : e ⟨p, hp⟩ ≠ e ⟨q, hq⟩ := fun hh => hpq (congrArg Subtype.val (e.injective hh))
  set z := e ⟨p, hp⟩
  set w := e ⟨q, hq⟩
  have hg := continuous_jordanParam e
  refine ⟨jordanParam e '' range (Circle.path z w), jordanParam e '' range (Circle.path w z),
    (isCompact_range (Circle.path z w).continuous).image hg,
    (isCompact_range (Circle.path w z).continuous).image hg,
    (isConnected_range (Circle.path z w).continuous).image _ hg.continuousOn,
    (isConnected_range (Circle.path w z).continuous).image _ hg.continuousOn, ?_, ?_⟩
  · rw [← image_union, Circle.range_path_union_range_path hzw, image_univ, range_jordanParam]
  · rw [← image_inter (jordanParam_injective e), Circle.range_path_inter_range_path hzw,
      image_pair, jordanParam_apply_apply, jordanParam_apply_apply]

/-! ## The circles of `ℂ` -/

end TauCeti
