/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Preconnected sets: disjoint open covers and compact injective images

A preconnected set covered by a family of pairwise disjoint open sets lies in each member of the
family that it meets. This is the form in which connectedness is used to show that a region
contained in a union of disjoint open cells lies in a single cell.

Dually, when a preconnected set is the union of a locally finite family of closed sets, any two
nonempty members are joined by a chain of members in which consecutive sets meet
(`IsPreconnected.transGen_of_iUnion_of_isClosed`). For instance, the irreducible components of a
connected Noetherian space form a connected intersection graph. Likewise, open sets covering a
preconnected set and each meeting it are joined by chains of members overlapping inside the set
(`IsPreconnected.reflTransGen_of_subset_biUnion`). The fibres `V ∩ f ⁻¹' {v}` of a map in a set
`V` are all preconnected once those over points of `f '' V` are, the others being empty
(`TauCeti.isPreconnected_inter_preimage_singleton_of_forall_mem_image`).

The same principle selects a limit: a function which tends to a finite subset of a Hausdorff
space along a filter in which arbitrarily small sets have preconnected images tends to a single
point of that subset (`Filter.Tendsto.exists_mem_tendsto_nhds`). For instance, near a point
whose punctured neighbourhoods are connected, a continuous function approaching a finite set
chooses one of its points.

An open set is not preconnected exactly when it is the union of two disjoint nonempty open sets
(`IsOpen.not_isPreconnected_iff`), as for clopen sets in Mathlib.

For `f` continuously mapping a preconnected set `s` into `u`, with `x ∈ s` and
`t ∈ closure s` at which `f` is continuous within `s`, `f t` lies in the closure of
`connectedComponentIn u (f x)` (`IsPreconnected.mem_closure_connectedComponentIn`).

A continuous injection on a compact set into a Hausdorff space is a closed embedding of that set,
so preconnectedness of the image is equivalent to preconnectedness of the set
(`IsCompact.isPreconnected_image_iff_of_injOn`). An inducing map, such as the inclusion of a
subspace, reflects connectedness of images (`Topology.IsInducing.isConnected_image`).

A continuous function on a preconnected set that is locally constant near each point where it
takes a given value `f z`, for some `z` in the set, is constant
(`IsPreconnected.eqOn_const_of_eventually_eq`). This is how a strong maximum principle spreads
from a neighbourhood of a maximum point to the whole domain.

In a `T₁` space, the connected component `connectedComponentIn s x` of a point isolated in `s` is
the point itself (`TauCeti.connectedComponentIn_eq_singleton`): the component is covered by the
open sets `{x}ᶜ` and a neighbourhood of `x` meeting `s` only at `x`, whose intersection misses `s`.

## Attribution

The closure lemma is adapted from `Mei/Topology/Connected/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), at
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Codex.
-/

public section

open Filter Function Set Topology

variable {α ι : Type*} [TopologicalSpace α]

namespace TauCeti

end TauCeti

/-- **Preconnectedness pulls back along a continuous injection on a compact set.** If `f` is
continuous and injective on a compact `K` with values in a Hausdorff space, then `f '' K` is
preconnected exactly when `K` is. -/
theorem IsCompact.isPreconnected_image_iff_of_injOn {β : Type*} [TopologicalSpace β] [T2Space β]
    {f : α → β} {K : Set α} (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : InjOn f K) :
    IsPreconnected (f '' K) ↔ IsPreconnected K := by
  -- On the subtype the restriction is a closed embedding, so it reflects preconnectedness.
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [isPreconnected_iff_preconnectedSpace (s := K), preconnectedSpace_iff_univ,
    ← (hf.domRestrict.isClosedEmbedding hinj.injective).isInducing.isPreconnected_image, image_univ,
    range_domRestrict]

namespace TauCeti

end TauCeti
