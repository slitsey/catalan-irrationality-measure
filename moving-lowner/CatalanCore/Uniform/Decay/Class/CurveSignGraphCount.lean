module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open scoped BigOperators

/-- Inserting degree-two vertices lets the same count handle loops and parallel
edges in a geometric level graph. -/
noncomputable def graphCycleRank {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V

private theorem graph_vertex_card_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  obtain ⟨T, hTG, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hcard := hT.ncard_edgeSet_add_card_connectedComponent
  have hcomp : Nat.card T.ConnectedComponent = Nat.card G.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent
    rw [hreach]
  rw [hcomp] at hcard
  rw [← hcard]
  exact Nat.add_le_add_right (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTG)) _

theorem graphCycleRank_add_vertex_card {V : Type*} [Finite V] (G : SimpleGraph V) :
    graphCycleRank G + Nat.card V = G.edgeSet.ncard + Nat.card G.ConnectedComponent :=
  Nat.sub_add_cancel (graph_vertex_card_le G)

theorem graphCycleRank_eq_zero_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    graphCycleRank G = 0 ↔ G.IsAcyclic := by
  constructor
  · intro hrank
    obtain ⟨T, hTG, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
    have hcard := hT.ncard_edgeSet_add_card_connectedComponent
    have hcomp : Nat.card T.ConnectedComponent = Nat.card G.ConnectedComponent := by
      unfold SimpleGraph.ConnectedComponent
      rw [hreach]
    rw [hcomp] at hcard
    have heuler := graphCycleRank_add_vertex_card G
    have hle : G.edgeSet.ncard ≤ T.edgeSet.ncard := by omega
    have hEq := SimpleGraph.edgeSet_injective
      (Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hTG) hle)
    rwa [← hEq]
  · intro hG
    simp [graphCycleRank, hG.ncard_edgeSet_add_card_connectedComponent]

section Incidence

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (ends : Finset V) (order : V → ℕ)
variable (hend : ∀ v ∈ ends, G.degree v = 1)
variable (hinterior : ∀ v ∉ ends, G.degree v = 2 * (order v + 1))

include hend hinterior

/-- The degree and Euler counts of §6. Boundary germs are separate leaves,
and each regular subdivision has order zero. -/
theorem graph_incidence :
    ends.card + 2 * graphCycleRank G =
      2 * Nat.card G.ConnectedComponent + 2 * ∑ v ∈ endsᶜ, order v := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [G.edgeFinset_card, Set.fintypeCard_eq_ncard] at hsum
  have hsplit := Finset.sum_add_sum_compl ends (fun v ↦ G.degree v)
  have hends : ∑ v ∈ ends, G.degree v = ends.card := by
    rw [Finset.sum_congr rfl hend]
    simp
  have hinside : ∑ v ∈ endsᶜ, G.degree v =
      2 * (∑ v ∈ endsᶜ, order v) + 2 * endsᶜ.card := by
    rw [Finset.sum_congr rfl (fun v hv ↦ hinterior v (Finset.mem_compl.mp hv))]
    simp only [Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Nat.mul_comm]
  have hcard : ends.card + endsᶜ.card = Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact ends.card_add_card_compl
  have heuler := graphCycleRank_add_vertex_card G
  omega

theorem disk_graph_incidence (hG : G.IsAcyclic) :
    ends.card = 2 * Nat.card G.ConnectedComponent + 2 * ∑ v ∈ endsᶜ, order v := by
  simpa [(graphCycleRank_eq_zero_iff G).2 hG] using graph_incidence G ends order hend hinterior

/-- The numerical annulus consequence uses one cut and hence a rank bound of one. -/
theorem annular_graph_count [Nonempty V] (hends : ends.card = 8)
    (horders : (∑ v ∈ endsᶜ, order v) = 4) (hrank : graphCycleRank G ≤ 1) :
    G.Connected ∧ graphCycleRank G = 1 := by
  have h := graph_incidence G ends order hend hinterior
  rw [hends, horders] at h
  haveI : Nonempty G.ConnectedComponent := G.nonempty_connectedComponent_iff.mpr ‹Nonempty V›
  have hpos : 0 < Nat.card G.ConnectedComponent := Nat.card_pos
  have hC : Nat.card G.ConnectedComponent = 1 := by omega
  exact ⟨(SimpleGraph.card_connectedComponent_eq_one_iff (G := G)).1 hC, by omega⟩

end Incidence

/-- The vertex and edge correspondences in the finite cut construction.
Each crossing contributes two distinct cut leaves; gluing retains one vertex
per pair and retains all oriented edges. -/
structure CutLeafGluing {W V : Type*} [Fintype W] [DecidableEq W]
    (cutGraph : SimpleGraph W) (graph : SimpleGraph V) (n : ℕ) where
  first : Fin n ↪ W
  second : Fin n ↪ W
  disjoint : ∀ i j : Fin n, first i ≠ second j
  vertices : V ≃ ↥((Finset.univ.map second)ᶜ)
  edges : cutGraph.edgeSet ≃ graph.edgeSet

theorem cut_vertex_count {W V : Type*} [Fintype W] [DecidableEq W] [Finite V]
    {cutGraph : SimpleGraph W} {graph : SimpleGraph V} {n : ℕ}
    (gluing : CutLeafGluing cutGraph graph n) :
    Nat.card V + n = Nat.card W := by
  rw [Nat.card_congr gluing.vertices]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using
    (Finset.univ.map gluing.second).card_compl_add_card

/-- Additive form of the cut relation, including empty graphs. -/
theorem cut_cycle_rank {W V : Type*} [Fintype W] [DecidableEq W] [Finite V]
    {cutGraph : SimpleGraph W} {graph : SimpleGraph V} {n : ℕ}
    (gluing : CutLeafGluing cutGraph graph n) (forest : cutGraph.IsAcyclic) :
    graphCycleRank graph + Nat.card cutGraph.ConnectedComponent =
      n + Nat.card graph.ConnectedComponent := by
  have hVertices := cut_vertex_count gluing
  have hEdges := Set.ncard_congr' gluing.edges
  have hDisk := forest.ncard_edgeSet_add_card_connectedComponent
  have hGraph := graphCycleRank_add_vertex_card graph
  omega

/-- The printed cut-disc count after eliminating the cut-disc component count. -/
theorem cut_end_count {W V : Type*} [Fintype W] [DecidableEq W] [Finite V]
    {cutGraph : SimpleGraph W} [DecidableRel cutGraph.Adj] {graph : SimpleGraph V}
    {n b : ℕ} (gluing : CutLeafGluing cutGraph graph n) (forest : cutGraph.IsAcyclic)
    (ends : Finset W) (order : W → ℕ)
    (hend : ∀ v ∈ ends, cutGraph.degree v = 1)
    (hinterior : ∀ v ∉ ends, cutGraph.degree v = 2 * (order v + 1))
    (hends : ends.card = b + 2 * n) :
    b + 2 * graphCycleRank graph =
      2 * Nat.card graph.ConnectedComponent + 2 * ∑ v ∈ endsᶜ, order v := by
  have hCount := disk_graph_incidence cutGraph ends order hend hinterior forest
  have hRank := cut_cycle_rank gluing forest
  omega

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.graph_incidence
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.graphCycleRank_eq_zero_iff
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.cut_cycle_rank
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.cut_end_count
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.annular_graph_count
