module

public import CatalanCore.Uniform.Decay.Class.CurveSignPairingPlan
public import CatalanCore.Uniform.Decay.Class.CurveSignGraphCount
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Finset
open scoped BigOperators

def PairingNode.valence : PairingNode → ℕ
  | .endGerm _ => 1
  | .levelVertex _ m => 2 * (m + 1)
  | .subdivision _ => 2

/-- Each occurrence contributes one at each endpoint. This also counts a
loop twice at its vertex, before any geometric subdivision. -/
def PairingPlan.incidentCount (p : PairingPlan) (v : ℕ) : ℕ :=
  ∑ e : Fin p.edges.size,
    ((if p.edges[e].1 = v then 1 else 0) + (if p.edges[e].2 = v then 1 else 0))

def PairingPlan.ValidEndpoints (p : PairingPlan) : Prop :=
  ∀ e : Fin p.edges.size, p.edges[e].1 < p.nodes.size ∧ p.edges[e].2 < p.nodes.size

private theorem sum_index_indicator {n index : ℕ} (bound : index < n) :
    (∑ v : Fin n, if index = v.val then (1 : ℕ) else 0) = 1 := by
  let i : Fin n := ⟨index, bound⟩
  rw [Finset.sum_eq_single i]
  · simp [i]
  · intro v _ different
    exact if_neg (fun eq => different (Fin.ext eq.symm))
  · simp

theorem PairingPlan.sum_incidentCount (p : PairingPlan) (valid : p.ValidEndpoints) :
    (∑ v : Fin p.nodes.size, p.incidentCount v.val) = 2 * p.edges.size := by
  unfold PairingPlan.incidentCount
  rw [Finset.sum_comm]
  have h (e : Fin p.edges.size) :
      (∑ v : Fin p.nodes.size, ((if p.edges[e].1 = v.val then (1 : ℕ) else 0) +
        (if p.edges[e].2 = v.val then 1 else 0))) = 2 := by
    rw [Finset.sum_add_distrib, sum_index_indicator (valid e).1, sum_index_indicator (valid e).2]
  simp_rw [h]
  simp [Nat.mul_comm]

/-- The adjacency graph forgets duplicate raw edge occurrences, so its
distinct unordered edges are bounded by the number of raw records. -/
theorem PairingPlan.simpleEdge_count_le (p : PairingPlan) : p.graph.edgeSet.ncard ≤ p.edges.size := by
  classical
  let pairs : List (Sym2 ℕ) := p.edges.toList.map (fun e => s(e.1,e.2))
  let table := pairs.toFinset
  have membership (e : p.graph.edgeSet) : Sym2.map (Fin.val : Fin p.nodes.size → ℕ) e.val ∈ table := by
    rcases e with ⟨sides, inGraph⟩
    revert inGraph
    refine Sym2.inductionOn sides (fun u v adjacent => ?_)
    have h := p.graph.mem_edgeSet.mp adjacent
    change u ≠ v ∧ ∃ e ∈ p.edges.toList,
      (e.1 = u.val ∧ e.2 = v.val) ∨ (e.1 = v.val ∧ e.2 = u.val) at h
    obtain ⟨_, edge, he, direction⟩ := h
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨edge, he, ?_⟩
    rw [Sym2.map_mk]
    rcases direction with forward | reverse
    · rw [forward.1, forward.2]
    · rw [reverse.1, reverse.2, Sym2.eq_swap]
  let embedding : p.graph.edgeSet → ↥table := fun e => ⟨_, membership e⟩
  have injective : Function.Injective embedding := by
    intro e f eq
    apply Subtype.ext
    exact Sym2.map.injective (fun a b h => Fin.ext h) (congrArg Subtype.val eq)
  have card := Nat.card_le_card_of_injective embedding injective
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at card
  exact card.trans (by simpa only [table, pairs, List.length_map, Array.length_toList]
    using pairs.toFinset_card_le)

private theorem sum_list_valences (nodes : List PairingNode) :
    (nodes.map PairingNode.valence).sum +
      (nodes.filter (fun node => match node with | .endGerm _ => true | _ => false)).length =
      2 * nodes.length +
        2 * (nodes.filterMap (fun node => match node with | .levelVertex _ m => some m | _ => none)).sum := by
  induction nodes with
  | nil => rfl
  | cons node tail ih =>
    cases node <;> simp [PairingNode.valence] at * <;> omega

/-- The indexed plan satisfies the bordered incidence identity as soon as its
local geometric valences match the counted raw endpoints. -/
theorem PairingPlan.endCount_eq (p : PairingPlan) (valid : p.ValidEndpoints)
    (counts : ∀ v : Fin p.nodes.size, p.incidentCount v.val = p.nodes[v].valence) :
    p.endCount + 2 * p.cycleRank = 2 * p.componentCount + 2 * p.vertexOrders.sum := by
  have graphBound := graphCycleRank_add_vertex_card p.graph
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← p.componentCount_eq] at graphBound
  have enough : p.nodes.size ≤ p.edges.size + p.componentCount := by
    have := p.simpleEdge_count_le
    omega
  have edgeCount := p.sum_incidentCount valid
  have valenceSum : (∑ v : Fin p.nodes.size, p.incidentCount v.val) =
      (p.nodes.toList.map PairingNode.valence).sum := by
    simp_rw [counts]
    have enumerated := congrArg Array.toList (Array.ofFn_getElem (xs := p.nodes))
    rw [Array.toList_ofFn] at enumerated
    rw [← enumerated, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have nodeCount := sum_list_valences p.nodes.toList
  change _ + p.endCount = 2 * p.nodes.toList.length + 2 * p.vertexOrders.sum at nodeCount
  rw [Array.length_toList, ← valenceSum, edgeCount] at nodeCount
  have rank := Nat.sub_add_cancel enough
  change p.cycleRank + p.nodes.size = p.edges.size + p.componentCount at rank
  omega

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.PairingPlan.endCount_eq
