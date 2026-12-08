/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Irreducible
public import Mathlib.SetTheory.Cardinal.Finite
public import CatalanCore.Carried.PlanarSeparation.Topology.PathComponent
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.ContinuousOn

/-!
# Connected components

This file records general topological properties of connected components, and of the quotient of a
space by them.

## Main declarations

* `TauCeti.preconnectedSpace_iff_subsingleton_connectedComponents`: a space is preconnected
  exactly when it has at most one connected component.
* `ConnectedComponents.carrierIn`: the ambient carrier of a connected component of a subtype,
  together with its characterization, connectedness, and partition properties.

* `ConnectedComponents.instMulActionOfContinuousConstSMul`: an action by continuous maps descends
  to connected components.
* `ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq`: points of a set lie in the same
  connected component of the subspace exactly when they have the same component in the set.
* `IsClopen.preimage_image_connectedComponentsMk`, `IsClopen.image_connectedComponentsMk`: a clopen
  set is saturated for the connected-components equivalence relation and has clopen image in
  `ConnectedComponents X`.
* `ConnectedComponents.clopensEquiv`: the clopen subsets of the space of connected components
  correspond to the clopen subsets of the space, by taking preimages.
* `ConnectedComponents.opens`: in a locally connected space, the connected component indexed by a
  point of the quotient, as an open set; these open sets partition the space.
* `Homeomorph.image_connectedComponent`: a homeomorphism maps a connected component onto
  the connected component of the image point.
* `TauCeti.frontier_connectedComponentIn_subset_compl_interior` and
  `TauCeti.frontier_connectedComponentIn_subset_compl`: in a locally connected space, a connected
  component of a set has its frontier outside the interior of that set (hence in the complement of
  an open set).
* `TauCeti.frontier_connectedComponentIn_sdiff_subset_compl_interior_union_closure`,
  `TauCeti.frontier_connectedComponentIn_sdiff_subset_closure`,
  `IsOpen.frontier_connectedComponentIn_sdiff_subset_closure`, and
  `IsClosed.frontier_connectedComponentIn_sdiff_subset`: a connected component of `Ω \ K` has its
  frontier in `(interior Ω)ᶜ ∪ closure K` (hence in `closure K`, or in `K` for closed `K`, when
  its frontier lies in `interior Ω`).
* `IsOpen.exists_subset_forall_connectedComponentIn_inter_nonempty`: in a locally connected
  space, an open set `U ⊇ K` contains an open neighbourhood `U'` of `K` all of whose
  connected components meet `K`.
* `IsOpen.joinedIn_of_mem_connectedComponentIn`: in a locally path-connected space, a point of an
  open set is joined to each point of its component by a path inside that component.
* `IsPreconnected.connectedComponentIn_eq_of_closure_inter_subset`: a preconnected set which is
  closed in a set `F` and is the part of `F` in an open set is the connected component in `F` of
  each of its points.
* `IsPreconnected.subset_connectedComponentIn_of_inter_closure_subset`: a preconnected set through
  a point of an open set `U` lies in the component of that point in `U`, as soon as it meets the
  closure of that component only inside `U`.
* `IsPreconnected.exists_mem_inter_closure_connectedComponentIn_sdiff`: a component of `U \ S`
  that is not all of a preconnected `U` has closure meeting `S ∩ U`.
* `Set.closure_connectedComponentIn_inter_self`: a component is closed relative to its set.
* `TauCeti.connectedComponent_eq_or_eq_of_forall_isClopen`: two points meeting every nonempty
  clopen set represent all connected components.
* `IsClosed.connectedComponentIn`: a connected component of a closed set is closed.
* `TauCeti.exists_isClopen_between_connectedComponent`: in a compact Hausdorff space, a clopen set
  sits between the connected component of a point and any open set containing it.
* `IsClosed.exists_isOpen_isCompact_closure_disjoint_frontier`: in a locally compact Hausdorff
  space, a compact connected component of a closed set `F` has an open neighbourhood with compact
  closure whose frontier misses `F`.
* `Continuous.exists_isOpen_forall_isCompact_inter_preimage_singleton`: in a locally compact
  Hausdorff space, a compact connected component of a level of a continuous map has an open
  neighbourhood meeting every level in a compact set.
* `Topology.IsInducing.image_connectedComponentIn_preimage`: a connected component of `F`
  contained in the range of an inducing map `f` is the image of the connected component of the
  preimage of `F`, for instance in a subspace containing it.
* `TauCeti.isClopen_connectedComponentIn_compl`: a component of `X \ K` that starts outside a
  neighbourhood `L` of `K` and misses its frontier is clopen.
* `TauCeti.connectedComponentIn_compl_inter_frontier_nonempty`: in a preconnected, locally
  connected Hausdorff space, a component of `X \ L` with noncompact closure crosses the frontier of
  every compact neighbourhood of a nonempty closed `L`.
* `TauCeti.exists_finset_connectedComponentIn_compl_eq`: only finitely many components of `X \ K`
  cross the frontier of a compact neighbourhood of a closed set `K`.
* `TauCeti.connectedComponentIn_eq_of_lt`: a preconnected set on which a function stays on one
  side of a value it never takes is a connected component.
* `TauCeti.connectedComponentIn_compl_Icc_eq_Ioi`, `TauCeti.connectedComponentIn_compl_Icc_eq_Iio`:
  the components of the complement of a closed interval are the two open half-lines.
* `TauCeti.isPreconnected_compl_of_isPreconnected_frontier`: in a preconnected space, an open set
  with preconnected frontier has preconnected complement.
* `TauCeti.isPreconnected_compl_of_isDiscrete`: removing from a preconnected space a closed
  discrete set, each point of which has small connected punctured neighbourhoods, leaves it
  preconnected.
* `TauCeti.instT1SpaceConnectedComponents`: the connected-components quotient of any topological
  space is a T1 space.
* `TauCeti.connectedComponentsSigmaHomeomorph`: a space whose connected components form a
  discrete space, for example a locally connected space, is homeomorphic to the disjoint union of
  its connected components.
* `TauCeti.finite_connectedComponents_of_finite_irreducibleComponents`: finiteness of the
  irreducible components implies finiteness of the connected components.
* `TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover`: each member of a finite pairwise
  disjoint closed cover is clopen.
* `TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ`: a space covered by finitely many
  pairwise disjoint closed connected sets has exactly as many connected components as sets.
* `TauCeti.connectedComponentIn_eq_of_natCard_eq_two`: if a set with exactly two connected
  components is split into two disjoint nonempty open sets, these are its components.
* `IsPreconnected.connectedComponentIn_union_eq_left`: a preconnected open set `u`, separated by a
  disjoint open set `v`, is a connected component of `u ∪ v`.
* `TauCeti.locallyFinite_connectedComponentIn_iff`: the distinct nonempty connected components of
  `s` are locally finite if and only if every point has a neighborhood meeting only finitely many
  components.
* `LocallyFinite.finite_image_connectedComponentIn_of_isCompact`: if the distinct nonempty
  connected components of `s` are locally finite, only finitely many meet any compact set.
* `Set.Finite.isOpen_preimage_connectedComponentIn_inter`,
  `Set.Finite.connectedComponentIn_inter_mem_nhdsWithin`: when `s ∩ U` has finitely many connected
  components, each component is relatively open in `s` (for open `U`) and belongs to `𝓝[s] x` (for
  `U ∈ 𝓝 x`).

## Attribution

The `mk_eq_mk_iff_mem_connectedComponentIn`, `carrierIn`, and `subset_carrierIn` material is
adapted from `Mei/Topology/Connected/Adjacency.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), at
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Codex.
-/

public section

open Function Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

namespace ConnectedComponents

variable {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

end ConnectedComponents

namespace ConnectedComponents

section Carrier

variable {s : Set X}

end Carrier

section Opens

open TopologicalSpace

variable [LocallyConnectedSpace X]

end Opens

end ConnectedComponents

namespace Homeomorph

end Homeomorph

namespace TauCeti

/-- **The frontier of a connected component of a set misses its interior.** In a locally connected
space, no frontier point of `connectedComponentIn F x` lies in `interior F`. -/
theorem frontier_connectedComponentIn_subset_compl_interior [LocallyConnectedSpace X] {F : Set X}
    (x : X) : frontier (connectedComponentIn F x) ⊆ (interior F)ᶜ := by
  intro y hy hyF
  obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVF⟩ :=
    (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp (isOpen_interior.mem_nhds hyF)
  obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hy.1 V hVo hyV
  have hVsub : V ⊆ connectedComponentIn F x := by
    rw [connectedComponentIn_eq hzC]
    exact hVc.isPreconnected.subset_connectedComponentIn hzV (hVF.trans interior_subset)
  exact hy.2 (hVo.subset_interior_iff.mpr hVsub hyV)

/-- **The frontier of a connected component of an open set misses the set.** Equivalently,
`frontier (connectedComponentIn F x) ∩ F = ∅`: the component is clopen in `F`. -/
theorem frontier_connectedComponentIn_subset_compl [LocallyConnectedSpace X] {F : Set X}
    (hF : IsOpen F) (x : X) : frontier (connectedComponentIn F x) ⊆ Fᶜ := by
  simpa only [hF.interior_eq] using frontier_connectedComponentIn_subset_compl_interior (F := F) x

end TauCeti
