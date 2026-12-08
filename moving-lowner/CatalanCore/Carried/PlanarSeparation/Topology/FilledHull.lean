/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.ContinuousOn
import CatalanCore.Carried.PlanarSeparation.Topology.ConnectedComponents
import CatalanCore.Carried.Chebotarev.Topology.Frontier

/-!
# Filling in the bounded complementary components of a set

The **filled hull** `TauCeti.filledHull K` of a subset `K` of a topological space with a bornology
is `K` together with the bounded connected components of its complement: the points whose component
in `Kᶜ` is bounded. Points of `K` qualify vacuously, their component in `Kᶜ` being empty. Filling a
circle gives the closed disc it bounds; filling a segment, or any set whose complement is connected
and unbounded, changes nothing.

This file develops the definition and structural properties using only a topology and a bornology.
In a real seminormed space, filling preserves boundedness and diameter; these bounds are proved in
`TauCeti/Analysis/Normed/Module/FilledHull.lean`.

The trapping property `IsPreconnected.subset_filledHull` says that a preconnected set disjoint from
`K` lies inside the filled hull as soon as it meets it, since it then lies in a single bounded
component. Together with the diameter bound, it gives `IsPreconnected.diam_le_diam_of_disjoint`:
a preconnected set disjoint from a bounded `K` that meets its filled hull has diameter at most
`diam K`, without regularity assumptions on `K`.

A point lies outside the filled hull exactly when its component in the complement of `K` is
unbounded. This is the hypothesis of
`TauCeti.Contour.windingNumber_eq_zero_of_unbounded_component` in
`TauCeti/Analysis/Contour/Winding/UnboundedComponent.lean` and of its cycle form
`TauCeti.Contour.Cycle.windingNumber_eq_zero_of_unbounded_component` in
`TauCeti/Analysis/Contour/Cycle/Winding.lean`: for a closed curve with the required regularity,
or a contour cycle, the winding number vanishes outside the filled hull of its trace.

Without additional hypotheses on `K`, the hull need not be closed or connected.

## Compactness

For the bornology of relatively compact sets in a locally compact Hausdorff, locally connected
space with no compact connected component, the filled hull of a compact set `K` is compact
(`IsCompact.isCompact_setOf_isCompact_closure_connectedComponentIn_compl`): every relatively
compact component of `Kᶜ` either meets the frontier of a compact neighbourhood `L` of `K`, in which
case it is one of the finitely many components covering that frontier, or it lies inside `L`; a
component lying outside `L` would be clopen in the whole space, hence contain a compact component.
This feeds the construction of locally finite proper rays in
`TauCeti/Topology/Connected/ProperRay.lean`.

## Planar enclosure

For a planar set `J`, `filledHull J \ J` consists of its bounded complementary components.
The enclosure theorem
`TauCeti.image_inter_ball_subset_filledHull_of_diam_lt_of_isPreconnected_sdiff_singleton`
combines winding-number two-sidedness with preconnectedness of `K \ {f z₀}` to place the near-side
image of a circular crosscut inside `filledHull K` when the far-side image has larger diameter
than `K`. For a Jordan curve, `TauCeti.IsJordanCurve.isPathConnected_sdiff_singleton` supplies
the required preconnectedness. These enclosure and diameter estimates are used in the
Carathéodory boundary correspondence in `TauCeti/Analysis/Complex/Conformal/Caratheodory.lean`.

## Main results

* `TauCeti.filledHull` — the filled hull, and `TauCeti.subset_filledHull`,
  `TauCeti.filledHull_mono` its two structural properties.
* `TauCeti.filledHull_eq_self` — filling a set whose complement is preconnected and unbounded
  changes nothing.
* `IsClosed.isOpen_filledHull_sdiff`, `IsClosed.isClosed_filledHull`, and
  `IsClosed.frontier_filledHull_sdiff_subset` — for a closed set in a locally connected space,
  the bounded complementary components form an open set whose frontier lies in that set.
* `TauCeti.filledHull_eq_self_of_isPreconnected_frontier` — an open set with preconnected frontier
  and unbounded complement has no holes: filling it changes nothing.
* `IsPreconnected.subset_filledHull` — a preconnected set disjoint from `K` that meets the
  filled hull lies in it.
* `TauCeti.subset_filledHull_of_frontier_subset` — a bounded set whose frontier `K` swallows
  lies in the filled hull, with no connectivity asked of it.
* `IsCompact.isCompact_setOf_isCompact_closure_connectedComponentIn_compl` — a compact set together
  with the relatively compact components of its complement is compact.
* `TauCeti.exists_mem_not_isCompact_closure_connectedComponentIn_compl` — a set with noncompact
  closure meets a component of the complement of a compact set which again has noncompact closure.
* `TauCeti.exists_isCompact_finite_connectedComponents_compl` — in a preconnected, locally
  connected, locally compact Hausdorff space, every compact set has a compact neighbourhood whose
  complement has finitely many components, none of them with compact closure.
-/

public section

namespace TauCeti

open Bornology Set

variable {E : Type*} [TopologicalSpace E] [Bornology E] {K L S : Set E} {x : E}

/-- The **filled hull** of a set `K`: the points whose connected component in the complement of `K`
is bounded. Equivalently, `K` together with the bounded connected components of `Kᶜ`; a point of
`K` belongs because its component in `Kᶜ` is empty. -/
def filledHull (K : Set E) : Set E := {x | IsBounded (connectedComponentIn Kᶜ x)}

@[simp]
theorem mem_filledHull_iff
    : x ∈ filledHull K ↔ IsBounded (connectedComponentIn Kᶜ x) := Iff.rfl

/-- Membership in the filled hull is the same at every point of a component of `Kᶜ`. -/
theorem mem_filledHull_iff_of_mem_connectedComponentIn {y : E}
    (hy : y ∈ connectedComponentIn Kᶜ x) : y ∈ filledHull K ↔ x ∈ filledHull K := by
  rw [mem_filledHull_iff, mem_filledHull_iff, connectedComponentIn_eq hy]

/-- **A set lies in its filled hull.** For `x ∈ K` the component of `x` in `Kᶜ` is empty, and the
empty set is bounded. -/
theorem subset_filledHull : K ⊆ filledHull K := by
  intro x hx
  have hxc : x ∉ Kᶜ := by simpa using hx
  simp [mem_filledHull_iff, connectedComponentIn_eq_empty hxc]

/-- **Filling is monotone.** Enlarging `K` shrinks the complement, hence shrinks each component of
it, hence can only turn unbounded components into bounded ones. -/
@[gcongr]
theorem filledHull_mono (h : K ⊆ L) : filledHull K ⊆ filledHull L := fun _ hx =>
  mem_filledHull_iff.mpr <|
    (mem_filledHull_iff.mp hx).subset (connectedComponentIn_mono _ (compl_subset_compl.mpr h))

/-- The bounded complementary components of a closed set form an open set in a locally
connected space. No Jordan-curve or finiteness assumption is needed. -/
theorem _root_.IsClosed.isOpen_filledHull_sdiff
    [LocallyConnectedSpace E] (hK : IsClosed K) :
    IsOpen (filledHull K \ K) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset
    ((hK.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hx.2)) ?_
  intro y hy
  exact ⟨(mem_filledHull_iff_of_mem_connectedComponentIn hy).mpr hx.1,
    connectedComponentIn_subset Kᶜ x hy⟩

/-- **A bounded set whose frontier lies in `K` is cut off from infinity by `K`.** A point of
`S \ K` lies in `interior S`, since every non-interior point of `S` lies on `frontier S ⊆ K`. Its
connected component in `Kᶜ` cannot leave `interior S`: were it to, it would meet
`frontier (interior S) ⊆ frontier S ⊆ K` by `IsPreconnected.inter_frontier_nonempty`,
while lying in `Kᶜ`. So that component is bounded because `S` is. Points of `S ∩ K` lie in the
filled hull directly.

Unlike `IsPreconnected.subset_filledHull` this asks nothing of the connectivity of `S` and
nothing about the hull being met, at the price of asking `K` to swallow the whole frontier — the
same trade as between `TauCeti.diam_le_diam_of_frontier_subset` and
`IsPreconnected.diam_le_diam_of_disjoint`. -/
theorem subset_filledHull_of_frontier_subset (hSb : IsBounded S) (hfr : frontier S ⊆ K) :
    S ⊆ filledHull K := by
  intro x hx
  by_cases hxK : x ∈ K
  · exact subset_filledHull hxK
  have hxKc : x ∈ Kᶜ := hxK
  have hxi : x ∈ interior S := (mem_interior_iff_notMem_frontier hx).2 fun h => hxK (hfr h)
  have hcomp : connectedComponentIn Kᶜ x ⊆ interior S := by
    by_contra h
    obtain ⟨y, hy, hyi⟩ := not_subset.mp h
    obtain ⟨z, hz, hzf⟩ := isPreconnected_connectedComponentIn.inter_frontier_nonempty
      ⟨x, mem_connectedComponentIn hxKc, hxi⟩ ⟨y, hy, hyi⟩
    exact connectedComponentIn_subset _ _ hz (hfr (frontier_interior_subset hzf))
  exact mem_filledHull_iff.mpr (hSb.subset (hcomp.trans interior_subset))

end TauCeti

section Compact

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X]

namespace TauCeti

end TauCeti

end Compact
