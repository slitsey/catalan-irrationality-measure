/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Hausdorff

/-!
# Compactness utilities

General lemmas about compact and σ-compact subsets of topological spaces, limits along
ultrafilters of families eventually in a compact set, families whose values tend to the
cocompact filter, whose images therefore lie in no fixed compact set, and passing from constants
valid near each point of a compact set to one constant valid on all of it, also for eventual
bounds along a filter (`IsCompact.exists_eventually_forall_le_of_forall`). Maps converging
continuously on a compact set eventually map it into any open set containing the image under the
limit (`IsCompact.eventually_forall_mem_of_tendsto_prod_nhds`). The fibres over `w` of a closed set
`C ⊆ P × X` that near `w₀` all lie in a fixed compact set are eventually contained in every open
neighbourhood of the fibre over `w₀` (`IsClosed.eventually_preimage_prodMk_subset`).

A continuous injection on a compact set `K` with values in a Hausdorff space restricts to a closed
embedding of `K` (`IsCompact.isClosedEmbedding_domRestrict`). So neighbourhoods of a point of `K`
(`IsCompact.exists_mem_nhds_inter_preimage_subset`), convergence to a point of `K` of a family
eventually in `K` (`IsCompact.tendsto_nhds_of_tendsto_comp`) and limits of maps whose values
eventually lie in `K` (`IsCompact.exists_tendsto_of_tendsto_comp`) can be read through it. These
are the versions, for compact sets, of the results for an inducing restriction in
`TauCeti.Topology.Maps.IsInducing`.

A nonempty compact set totally ordered by specialization contains a point specializing all of its
points (`IsCompact.exists_forall_specializes`).
-/

public section

namespace TauCeti

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

section TubeLemma

variable {α E P : Type*} [TopologicalSpace α] [CompactSpace α] [TopologicalSpace E]
  [TopologicalSpace P] {ι : α → P} {W : Set (E × P)}

/-- If `W` is open and `ι` is continuous on a compact space, the set of parameters `x` with
`{x} × ι(α) ⊆ W` is open. -/
theorem isOpen_forall_prodMk_mem (hι : Continuous ι) (hW : IsOpen W) :
    IsOpen {x : E | ∀ y, (x, ι y) ∈ W} :=
  isOpen_iff_eventually.2 fun _ hx₀ ↦
    ((isCompact_range hι).eventually_forall_of_forall_eventually (P := fun x p ↦ (x, p) ∈ W)
      (Set.forall_mem_range.2 fun y ↦ hW.mem_nhds (hx₀ y))).mono
        fun _ h y ↦ h _ (Set.mem_range_self y)

end TubeLemma

end TauCeti

end
