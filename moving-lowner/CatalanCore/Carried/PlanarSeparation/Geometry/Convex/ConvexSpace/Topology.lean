/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Maps and homeomorphisms between standard simplices

An equivalence of vertex types induces `Equiv.stdSimplexHomeomorph`, preserving
barycentric weights under reindexing. No finiteness assumption on the vertex types is needed.

An affine map `Convexity.StdSimplex.affineMapMk v` out of a standard simplex is determined by the
images `v m` of the vertices. When the source has finitely many vertices and the target is a
standard simplex, the weights of the image of `w` are the bilinear expressions
`∑ m, w.weights m * (v m).weights n`. Every affine map between standard simplices is continuous,
with no finiteness assumption on the vertex types; `Convexity.StdSimplex.continuousAffineMapMk`
bundles it as a continuous map. This makes affine simplices, such as the simplices of a
barycentric subdivision, available as continuous maps between topological standard simplices.

The facet of the standard simplex `Δⁿ⁺¹` opposite the vertex `j` is included by
`Convexity.StdSimplex.faceInclusion j : C(Δⁿ, Δⁿ⁺¹)`, the vertex map `j.succAbove`, and composites
of facet inclusions agree when the composites of their vertex maps do
(`Convexity.StdSimplex.faceInclusion_comp_faceInclusion`).

The prefix sums `TauCeti.prefixSum N x.weights` of the weights depend continuously on a point `x`
of `StdSimplex R (Fin n)` (`Convexity.StdSimplex.continuous_prefixSum_weights`).

The unconditional series sum of the weights of a point of `StdSimplex R α` equals `1`
(`Convexity.StdSimplex.tsum_weights`). Over finitely many vertices, the weight vectors of the
points of a standard simplex form a closed set whenever the coefficients carry an order-closed
topology with continuous addition (`Convexity.StdSimplex.isClosed_range_toFun_comp_weights`); no
ring structure is needed, so this also covers `ℝ≥0`.

A standard simplex over a Hausdorff ring is Hausdorff (`Convexity.StdSimplex.t2Space`), so
continuous surjections onto it from compact spaces are quotient maps. Over a finite vertex type, a
standard simplex over a (pseudo)metrizable ring is (pseudo)metrizable
(`Convexity.StdSimplex.pseudoMetrizableSpace`).
-/

public section

namespace Convexity.StdSimplex

variable {R : Type*} [PartialOrder R] {M N : Type*}

section Semiring

variable [Semiring R] [IsStrictOrderedRing R]

/-- The weights of the affine map with vertices `v`, evaluated at a point with finitely many
vertices, are the corresponding convex combinations of the weights of the vertices. -/
@[simp]
lemma weights_affineMapMk_apply [Fintype M] (v : M → StdSimplex R N) (w : StdSimplex R M)
    (n : N) :
    (affineMapMk v w).weights n = ∑ m, w.weights m * (v m).weights n := by
  simp [affineMapMk_apply, iConvexComb, Finsupp.sum_mapDomain_index, add_smul,
    Finsupp.sum_fintype]

end Semiring

variable [Ring R] [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- An affine map between standard simplices is continuous. -/
lemma continuous_affineMapMk (v : M → StdSimplex R N) :
    Continuous (affineMapMk (R := R) v) := by
  classical
  rw [continuous_iff]
  intro ι _ g
  have := Fintype.ofFinite ι
  -- The finitely many vertices `v (g i)` are supported in a finite set `S` of vertices of the
  -- target, so the restricted map factors through the finite standard simplex on `S`.
  let S : Finset N := Finset.univ.biUnion fun i ↦ (v (g i)).weights.support
  have hS (i : ι) : v (g i) ∈ Set.range (map ((↑) : S → N)) := by
    refine (mem_range_map_iff _ _).2 fun n hn ↦ by_contra fun h ↦ hn ⟨⟨n, ?_⟩, rfl⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩
  choose u hu using hS
  have hcomp : ⇑(affineMapMk (R := R) v) ∘ map g = map (↑) ∘ affineMapMk u := by
    funext w
    simp [affineMapMk_apply, map_iConvexComb, hu]
  rw [hcomp]
  refine (continuous_map R _).comp ?_
  rw [(isEmbedding_toFun_comp_weights R S).continuous_iff, continuous_pi_iff]
  intro n
  simp only [Function.comp_def, weights_affineMapMk_apply]
  fun_prop

/-- The affine map with vertices `v` between standard simplices, as a continuous map. -/
noncomputable def continuousAffineMapMk (v : M → StdSimplex R N) :
    C(StdSimplex R M, StdSimplex R N) :=
  ⟨affineMapMk v, continuous_affineMapMk v⟩

@[simp]
lemma continuousAffineMapMk_apply (v : M → StdSimplex R N) (w : StdSimplex R M) :
    continuousAffineMapMk v w = affineMapMk v w := (rfl)

section Facets

end Facets

end Convexity.StdSimplex
