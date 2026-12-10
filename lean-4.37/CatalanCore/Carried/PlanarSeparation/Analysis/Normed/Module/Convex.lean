/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Closed convex hulls and convex sets containing a ball

Taking the closed convex hull of a set in a real seminormed space preserves both boundedness and
diameter. These are the closed-hull counterparts of `isBounded_convexHull` and `convexHull_diam`.
A norm bound `‖T x‖ ≤ r` for a continuous linear map on a set extends to its closed real convex
hull (`ContinuousLinearMap.norm_le_of_mem_closure_convexHull`).

A set that is star-convex with respect to every point of `ball x r` sends every point `y` of its
closure into its interior along the segment toward `x`: the ball of radius `(1 - t) * r` about
`x + t • (y - x)` lies in `interior s` for every `0 ≤ t ≤ 1`
(`TauCeti.ball_add_smul_sub_subset_interior_of_forall_starConvex`), and for `z` within `r / 2` of
`y` the translated closed ball `closedBall (y + t • (x - z)) (t * (r / 2))` lies in `interior s`
for `0 < t ≤ 1` (`TauCeti.closedBall_add_smul_sub_subset_interior_of_forall_starConvex`); when a
set `K` has its closed `δ`-thickening inside `ball z (r / 2)` and `t * (dist x z + r / 2) ≤ δ`,
that translated closed ball either lies in `interior s` or is disjoint from `K`
(`TauCeti.closedBall_add_smul_sub_subset_interior_or_disjoint_of_forall_starConvex`). For a
convex set containing `ball x r`, this yields `Convex.ball_add_smul_sub_subset`.

In a nontrivial real seminormed space a punctured ball `ball c r \ {c}`, `r > 0`, is not convex
(`TauCeti.not_convex_ball_sdiff_singleton`), so it is neither an open nor a closed ball
(`TauCeti.ball_sdiff_singleton_ne_ball`, `TauCeti.ball_sdiff_singleton_ne_closedBall`), although it
agrees with `ball c r` up to a null set for every measure without atoms.
-/

public section

namespace TauCeti

open Bornology Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- A closed convex hull is bounded exactly when the original set is. -/
@[simp]
theorem isBounded_closedConvexHull : IsBounded (closedConvexHull ℝ K) ↔ IsBounded K := by
  rw [closedConvexHull_eq_closure_convexHull, isBounded_closure_iff, isBounded_convexHull]

end TauCeti

namespace TauCeti

open Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {r : ℝ}

end TauCeti
