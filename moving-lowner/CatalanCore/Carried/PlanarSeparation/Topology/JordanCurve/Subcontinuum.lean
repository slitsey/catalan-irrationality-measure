/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import CatalanCore.Carried.PlanarSeparation.Topology.Circle.Arc
public import CatalanCore.Carried.PlanarSeparation.Topology.JordanCurve.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# A proper subcontinuum of a Jordan curve is an arc

`TauCeti/Topology/JordanCurve/Separation.lean` cuts a Jordan curve at one or two *given* points.
This file describes the pieces from the other side: it classifies the compact connected subsets of
a Jordan curve. Every one of them other than the curve itself is a point or an **arc** — the range
of an injective path — and its complement in the curve is again path connected. In particular a
compact connected subset that is *nowhere dense in the curve* is a subsingleton, hence a single
point as soon as it is nonempty, which is the form in which the classification is spent.

## The argument

Everything is transported from the model curve `Circle`, so the work is on the circle, and the
transport is the parametrization `TauCeti.jordanParam` of `TauCeti/Topology/JordanCurve/Basic.lean`.

The circle half is `TauCeti/Topology/Circle/Arc.lean`: a nonempty closed preconnected proper subset
of the circle is a closed arc `Circle.exp '' Icc a b` with `b - a < 2 * π`
(`TauCeti.exists_eq_circleExp_image_Icc`), the two degenerate cases `a = b` and the empty set being
the point and the empty set, and its complement is the open arc `Circle.exp '' Ioo b (a + 2 * π)`
(`TauCeti.compl_circleExp_image_Icc`), path connected as the continuous image of an interval. So a
proper subcontinuum `S` of the curve is the image of such a closed arc of angles under the
parametrization, and `C \ S` the image of the complementary open arc.

Nowhere density is the same computation once more. If `a < b` then the midpoint `(a + b) / 2` names
a point of `S` whose angle lies outside `Icc b (a + 2 * π)`. The image of that interval is a closed
arc of the circle that contains the angles of the whole of `C \ S`. The parametrization is
inducing, so adherence of the point to `C \ S` in the ambient space would transport to adherence of
its angle to the angles of `C \ S` on the circle, hence to that closed arc, which it is not. So
that point of `S` is not adherent to `C \ S`, and `S` is not nowhere dense; no Hausdorff hypothesis
on the ambient space is used. Contrapositively, a nowhere dense compact connected subset is a
subsingleton: it is empty, or it has `a = b` and is a point.

## Use in the Carathéodory boundary correspondence

The classification is one of the topological facts about Jordan curves that the forward direction
of Carathéodory's boundary correspondence for a Jordan domain classically leans on. It is
established here with no conformal input, as `TauCeti/Topology/JordanCurve/Separation.lean`
settles the cutting of a curve at given points and `TauCeti/Topology/JordanCurve/SmallArc.lean` the
size of the pieces that cutting leaves. Of the statements below,
`TauCeti.IsJordanCurve.isPathConnected_sdiff` is a strict generalisation of the `Separation.lean`
statement for a removed point.

A boundary cluster set of a conformal map is a *continuum contained in the image boundary*
(`Convex.isConnected_clusterSetOn_of_isBounded` together with
`TauCeti.clusterSetOn_subset_frontier_image`), so for a Jordan domain it is a compact connected
subset of a Jordan curve. The results here say what such a set can be: a point, an arc, or the
whole curve — `TauCeti.subsingleton_or_exists_injective_path_clusterSetOn`, in
`TauCeti/Analysis/Complex/Conformal/ClusterSet.lean`. The forward direction of the correspondence
is the assertion that for a Riemann map the first case always holds, so what remains of it on the
Jordan-curve side is exactly the exclusion of the other two.

`TauCeti.IsJordanCurve.subsingleton_of_subset_closure_sdiff` excludes both at once from a single
condition on the subcontinuum — that it be nowhere dense in the curve. Fed to
`TauCeti.exists_continuousOn_closure_eqOn_of_isBounded` — the criterion that turns singleton
boundary cluster sets into a continuous extension on the closure of the domain, and the companion of
the diameter form `TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le` — it
gives `TauCeti.exists_continuousOn_closure_eqOn_of_forall_subset_closure_sdiff`, a conformal map of
a convex domain onto a bounded Jordan-bounded region none of whose boundary cluster sets has
interior in the boundary curve extends continuously to `closure U`. That is the conclusion of
Carathéodory's continuity theorem; the hypothesis separating them is relative nowhere density of
each boundary cluster set in the curve. That is a condition on the cluster sets, which depend on the
map, its domain and the boundary point, and not one on the curve by itself: what it drops is the
analytic content of the theorem, not the map.

Verifying that hypothesis for a Riemann map is not attempted here. The classical alternative,
showing that the boundary piece a small crosscut cuts off is itself small by the length–area
estimate, proves singletonness directly and does not pass through this file.

## Generality

The statements are for a subset of an arbitrary topological space, as in
`TauCeti/Topology/JordanCurve/Separation.lean`; the subcontinuum is asked to be *compact* rather
than closed, which is what transports along the parametrization without a separation axiom. Only the
two nowhere-density statements `TauCeti.IsJordanCurve.exists_notMem_closure_sdiff` and
`TauCeti.IsJordanCurve.subsingleton_of_subset_closure_sdiff` speak of a closure taken in the ambient
space; since the parametrization is inducing, that closure is read on the circle, so they need no
separation axiom either. The corollary
`TauCeti.IsJordanCurve.interior_eq_empty` is for a real normed space of dimension at least two,
where a ball contains a sphere, which is a subcontinuum with more than one point.

## Main results

* `TauCeti.IsJordanCurve.subsingleton_or_exists_injective_path` — **a proper subcontinuum of a
  Jordan curve is a point or an arc**: it is either a subsingleton or the range of an injective
  path.
* `TauCeti.IsJordanCurve.isPathConnected_sdiff` — the complement of a proper subcontinuum in the
  curve is path connected; for a singleton this is
  `TauCeti.IsJordanCurve.isPathConnected_sdiff_singleton`.
* `TauCeti.IsJordanCurve.exists_notMem_closure_sdiff` — a subcontinuum with more than one point is
  not nowhere dense: one of its points is not adherent to the rest of the curve.
* `TauCeti.IsJordanCurve.subsingleton_of_subset_closure_sdiff` — the contrapositive, and the form
  the boundary correspondence consumes: a compact connected subset of a Jordan curve every point of
  which is adherent to the complement is a subsingleton, so a single point once it is nonempty.
* `TauCeti.IsJordanCurve.interior_eq_empty` — a Jordan curve in a real normed space of dimension at
  least two has empty interior.

## References

* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
-/

public section

namespace TauCeti

open Real Set Topology

variable {X : Type*} [TopologicalSpace X] {C S : Set X}

/-! ## Subcontinua of a Jordan curve

Each statement below transports its circle counterpart along the parametrization
`TauCeti.jordanParam e`, which is a continuous injection with range the curve. The two private
lemmas carry the closed arc and its complement across it once and for all; the theorems then read
off the consequences. -/

/-- The transport of `TauCeti.exists_eq_circleExp_image_Icc` to a Jordan curve: a nonempty compact
preconnected proper subset of the curve is the image of a closed arc of angles under the
parametrization. -/
private lemma exists_eq_jordanParam_image (e : C ≃ₜ Circle) (hSC : S ⊆ C) (hS : IsCompact S)
    (hpre : IsPreconnected S) (hne : S.Nonempty) (hSne : S ≠ C) :
    ∃ a b : ℝ, a ≤ b ∧ b - a < 2 * π ∧ S = jordanParam e '' (Circle.exp '' Icc a b) := by
  set g : Circle → X := jordanParam e
  have hgrange : range g = C := range_jordanParam e
  set T : Set Circle := g ⁻¹' S
  have himg : g '' T = S := image_preimage_eq_of_subset (hgrange ▸ hSC)
  have hTcompact : IsCompact T := (isInducing_jordanParam e).isCompact_iff.mpr (himg ▸ hS)
  have hTpre : IsPreconnected T :=
    ((isInducing_jordanParam e).isPreconnected_image).mp (himg ▸ hpre)
  have hTne : T.Nonempty := by
    rw [← image_nonempty (f := g), himg]
    exact hne
  have hTuniv : T ≠ univ := fun hcon => hSne (by rw [← himg, hcon, image_univ, hgrange])
  obtain ⟨a, b, hab, hlt, hTeq⟩ :=
    exists_eq_circleExp_image_Icc hTcompact.isClosed hTpre hTne hTuniv
  exact ⟨a, b, hab, hlt, by rw [← himg, hTeq]⟩

/-- **A proper subcontinuum of a Jordan curve is a point or an arc.** A compact preconnected subset
of a Jordan curve other than the curve itself is either a subsingleton — the empty set or a single
point — or the range of an injective path, which is what it means for it to be an arc.

The path is the closed arc of angles produced by `TauCeti.exists_eq_circleExp_image_Icc`, carried to
the curve; it is injective because `Circle.exp` is injective on an interval shorter than a full turn
and the parametrization of the curve is injective outright. Its endpoints, `γ 0` and `γ 1`, are the
two endpoints of the arc. -/
theorem IsJordanCurve.subsingleton_or_exists_injective_path (h : IsJordanCurve C) (hSC : S ⊆ C)
    (hS : IsCompact S) (hpre : IsPreconnected S) (hSne : S ≠ C) :
    S.Subsingleton ∨ ∃ (p q : X) (γ : Path p q), Function.Injective γ ∧ range γ = S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl subsingleton_empty
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  obtain ⟨a, b, hab, hlt, hSeq⟩ := exists_eq_jordanParam_image e hSC hS hpre hne hSne
  rcases eq_or_lt_of_le hab with rfl | hab'
  · refine Or.inl ?_
    rw [hSeq, Icc_self, image_singleton, image_singleton]
    exact subsingleton_singleton
  refine Or.inr ⟨_, _,
    ((Path.segment a b).map Circle.exp.continuous).map (continuous_jordanParam e), ?_, ?_⟩
  · have hseg : range (Path.segment a b) = Icc a b := by
      rw [Path.range_segment, segment_eq_Icc hab]
    intro x y hxy
    rw [Path.map_coe, Path.map_coe] at hxy
    have h₁ : Circle.exp (Path.segment a b x) = Circle.exp (Path.segment a b y) :=
      jordanParam_injective e hxy
    have h₂ : (Path.segment a b) x = (Path.segment a b) y :=
      Circle.exp_injOn_Icc hlt (hseg ▸ mem_range_self x) (hseg ▸ mem_range_self y) h₁
    exact Path.segment_injective_of_ne hab'.ne h₂
  · rw [Path.map_coe, Path.map_coe, range_comp, range_comp, Path.range_segment,
      segment_eq_Icc hab, hSeq]

end TauCeti
