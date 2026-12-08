/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Identifying the image of a compact set by its fibres

Let `π : X → Y` be continuous on a compact set `S ⊆ X`, with `Y` Hausdorff. To identify the image
`π '' S` with a model space `T`, it suffices to give a continuous surjection `S → T` onto a
Hausdorff space with the same fibres as `π`. The map `S → π '' S` is a quotient map, since `S` is
compact, so `f` descends to a continuous bijection `π '' S → T` from a compact space to a Hausdorff
one. The same compactness argument makes a continuous injection on a compact set a homeomorphism
onto its Hausdorff image, `IsCompact.imageHomeomorph`.
-/

public section

open Set Function

namespace TauCeti

end TauCeti

namespace IsCompact

/-- A continuous injection defined on a compact set is a homeomorphism onto its image, when the
image is Hausdorff. This is the set-level form of `Continuous.homeoOfEquivCompactToT2`. -/
noncomputable def imageHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set X} (hC : IsCompact C) {g : X → Y} (hg : ContinuousOn g C)
    (hgi : InjOn g C) [T2Space (g '' C)] : C ≃ₜ g '' C :=
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  Continuous.homeoOfEquivCompactToT2 (f := hgi.bijOn_image.equiv g)
    (hg.mapsToRestrict hgi.bijOn_image.mapsTo)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X} (hC : IsCompact C)
  {g : X → Y} (hg : ContinuousOn g C) (hgi : InjOn g C) [T2Space (g '' C)]

end IsCompact
