/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Point-set topology of path components

Paths and path homotopies based in `pathComponent x₀` remain in that component, without any
local path-connectedness assumption. This gives path connectedness of the component as a
subspace; under local path connectedness of the ambient space, openness of path components also
gives local path connectedness of the subspace.

## Main declarations

* `TauCeti.homotopic_pathComponent_of_map_subtypeVal_homotopic`: path homotopies reflect along
  the inclusion of a path component.
* Instances making `↥(pathComponent x₀)` path connected and locally path connected.
* `TauCeti.pathComponentSelf`: a point viewed in its own path component.
* `ZerothHomotopy.mk_eq_mk_iff`: two points have the same path component exactly when they are
  joined by a path.
* `Joined.eq_of_totallyDisconnectedSpace` and
  `ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace`: in a totally disconnected space,
  the path components are the points.
* `Homeomorph.joined_iff` and `Homeomorph.zerothHomotopyCongr`: a homeomorphism preserves and
  reflects being joined by a path, so it induces a bijection of path components.
* `TauCeti.PathComponentBasepoints`: a choice of a basepoint in each path component, with
  `TauCeti.PathComponentBasepoints.choose` giving one. Each chosen basepoint is joined to the
  points of its component (`TauCeti.PathComponentBasepoints.joined_point_mk`).
* `Continuous.pathComponent_subset_preimage`: the preimage of a union of path components under a
  continuous map is a union of path components.
* `Path.subtypeHomeomorphOfPathComponentSubset`: paths in a subspace containing the path component
  of their source are the paths in the ambient space. In particular the loop space of a path
  component, at any of its points, is the loop space of the ambient space at that point.
-/

public section

open scoped unitInterval
open Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (x₀ : X)

/-- In a totally disconnected space, points joined by a path are equal. -/
theorem _root_.Joined.eq_of_totallyDisconnectedSpace [TotallyDisconnectedSpace X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  simpa using (isPreconnected_range γ.continuous).subsingleton
    (Set.mem_range_self 0) (Set.mem_range_self 1)

/-- In a totally disconnected space, distinct points lie in distinct path components. -/
theorem _root_.ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] : Function.Injective (ZerothHomotopy.mk (X := X)) :=
  fun _ _ h ↦ Joined.eq_of_totallyDisconnectedSpace (Quotient.exact h)

section Homeomorph

variable {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)

end Homeomorph


end TauCeti

namespace Path

variable {X : Type*} [TopologicalSpace X]

end Path
