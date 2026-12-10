/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Real

set_option autoImplicit true

public section

open Bornology Metric Set

namespace AddSubgroup

section MetricSpace

variable {E : Type*} [AddGroup E] [MetricSpace E] [IsTopologicalAddGroup E] [ProperSpace E]

/-- A discrete additive subgroup of a proper metric additive group meets a bounded set in a finite
set. -/
theorem finite_inter (L : AddSubgroup E) [DiscreteTopology L] {s : Set E} (hs : IsBounded s) :
    (s ∩ (L : Set E)).Finite :=
  Metric.finite_isBounded_inter_isClosed
    (SetLike.isDiscrete_iff_discreteTopology.2 ‹DiscreteTopology L›) hs
    AddSubgroup.isClosed_of_discreteTopology

end MetricSpace

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- A set whose points are pairwise at distance at most `r` carries at most as many points of a
discrete additive subgroup as the closed ball of radius `r` centred at the origin does. -/
theorem ncard_inter_le_ncard_closedBall_inter (L : AddSubgroup E) [DiscreteTopology L]
    {s : Set E} {r : ℝ} (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r) :
    (s ∩ (L : Set E)).ncard ≤ (closedBall (0 : E) r ∩ (L : Set E)).ncard := by
  rcases (s ∩ (L : Set E)).eq_empty_or_nonempty with h | ⟨z, hzs, hzL⟩
  · simp [h]
  refine ncard_le_ncard_of_injOn (· - z) (fun x ⟨hxs, hxL⟩ ↦ ⟨?_, L.sub_mem hxL hzL⟩)
    sub_left_injective.injOn (L.finite_inter isBounded_closedBall)
  simpa [dist_eq_norm] using hs x hxs z hzs

/-- A cover of `X` by finitely many sets of diameter at most `ρ` bounds the number of points of a
discrete subgroup in `X` by the number of sets times the number of points of the subgroup in the
closed ball of radius `ρ`. -/
theorem ncard_inter_le_card_mul_ncard_closedBall_inter {ι : Type*} [Fintype ι] (L : AddSubgroup E)
    [DiscreteTopology L] {X : Set E} (P : ι → Set E) {ρ : ℝ} (hcov : X ⊆ ⋃ p, P p)
    (hdist : ∀ p, ∀ u ∈ P p, ∀ v ∈ P p, dist u v ≤ ρ) :
    (X ∩ (L : Set E)).ncard ≤ Fintype.card ι * (closedBall (0 : E) ρ ∩ (L : Set E)).ncard := by
  calc (X ∩ (L : Set E)).ncard
      ≤ (⋃ p, P p ∩ (L : Set E)).ncard := by
        refine Set.ncard_le_ncard ?_ (Set.finite_iUnion fun p ↦
          L.finite_inter (Metric.isBounded_iff.2 ⟨ρ, fun _ hu _ hv ↦ hdist p _ hu _ hv⟩))
        rw [← Set.iUnion_inter]
        exact Set.inter_subset_inter_left _ hcov
    _ ≤ ∑ p, (P p ∩ (L : Set E)).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _p : ι, (closedBall (0 : E) ρ ∩ (L : Set E)).ncard :=
        Finset.sum_le_sum fun p _ ↦
          AddSubgroup.ncard_inter_le_ncard_closedBall_inter L (hdist p)
    _ = _ := by simp

end AddSubgroup

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]


end Submodule
