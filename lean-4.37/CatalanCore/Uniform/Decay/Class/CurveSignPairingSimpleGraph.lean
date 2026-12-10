module

public import CatalanCore.Uniform.Decay.Class.CurveSignPairingPlanCounts
public import CatalanCore.Uniform.Decay.Class.CurveSignCutCirculation

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

/-- The geometric subdivision has removed loops and duplicate unordered
edges. The finite test uses the actual decoded endpoint pairs. -/
def PairingPlan.checkSimpleEdges (p : PairingPlan) : Bool :=
  decide (∀ e : Fin p.edges.size, p.edges[e].1 ≠ p.edges[e].2) &&
    decide ((p.edges.toList.map (fun e => s(e.1,e.2))).Nodup)

theorem PairingPlan.edgeCount_eq_of_checkSimpleEdges (p : PairingPlan)
    (valid : p.ValidEndpoints) (checked : p.checkSimpleEdges = true) :
    p.graph.edgeSet.ncard = p.edges.size := by
  simp only [PairingPlan.checkSimpleEdges, Bool.and_eq_true, decide_eq_true_eq] at checked
  let a (e : Fin p.edges.size) : Fin p.nodes.size := ⟨p.edges[e].1, (valid e).1⟩
  let b (e : Fin p.edges.size) : Fin p.nodes.size := ⟨p.edges[e].2, (valid e).2⟩
  have adj (e : Fin p.edges.size) : p.graph.Adj (a e) (b e) := by
    change a e ≠ b e ∧ ∃ pair ∈ p.edges.toList,
      (pair.1 = (a e).val ∧ pair.2 = (b e).val) ∨ (pair.1 = (b e).val ∧ pair.2 = (a e).val)
    refine ⟨fun same => checked.1 e (congrArg Fin.val same), p.edges[e], ?_, Or.inl ⟨rfl, rfl⟩⟩
    change p.edges[e.val] ∈ p.edges.toList
    rw [← Array.getElem_toList]
    exact List.getElem_mem (h := by simpa only [Array.length_toList] using e.isLt)
  let code (e : Fin p.edges.size) : p.graph.edgeSet := ⟨s(a e,b e), p.graph.mem_edgeSet.mpr (adj e)⟩
  have injective : Function.Injective code := by
    intro e f equal
    have raw := congrArg (fun edge : p.graph.edgeSet => Sym2.map Fin.val edge.val) equal
    change s((p.edges[e.val]).1,(p.edges[e.val]).2) = s((p.edges[f.val]).1,(p.edges[f.val]).2) at raw
    let pairs := p.edges.toList.map (fun z => s(z.1,z.2))
    have eIn : e.val < pairs.length := by simpa only [pairs, List.length_map, Array.length_toList] using e.isLt
    have fIn : f.val < pairs.length := by simpa only [pairs, List.length_map, Array.length_toList] using f.isLt
    have atPair : pairs[e.val] = pairs[f.val] := by
      simpa only [pairs, List.getElem_map, Array.getElem_toList] using raw
    exact Fin.ext ((List.Nodup.getElem_inj_iff checked.2).mp atPair)
  have surjective : Function.Surjective code := by
    rintro ⟨pair, hpair⟩
    revert hpair
    refine Sym2.inductionOn pair ?_
    intro u v occurs
    have around := p.graph.mem_edgeSet.mp occurs
    change u ≠ v ∧ ∃ e ∈ p.edges.toList,
      (e.1 = u.val ∧ e.2 = v.val) ∨ (e.1 = v.val ∧ e.2 = u.val) at around
    obtain ⟨_, edge, he, oriented⟩ := around
    obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp he
    let j : Fin p.edges.size := ⟨i, by simpa only [Array.length_toList] using hi⟩
    have atEdge : p.edges[j] = edge := by
      change p.edges[i] = edge
      simpa only [Array.getElem_toList] using atI
    refine ⟨j, Subtype.ext ?_⟩
    change s(a j,b j) = s(u,v)
    rcases oriented with left | right
    · have ea : a j = u := Fin.ext ((congrArg Prod.fst atEdge).trans left.1)
      have eb : b j = v := Fin.ext ((congrArg Prod.snd atEdge).trans left.2)
      rw [ea, eb]
    · have ea : a j = v := Fin.ext ((congrArg Prod.fst atEdge).trans right.1)
      have eb : b j = u := Fin.ext ((congrArg Prod.snd atEdge).trans right.2)
      rw [ea, eb, Sym2.eq_swap]
  have rank := Nat.card_congr (Equiv.ofBijective code ⟨injective, surjective⟩)
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using rank.symm

theorem PairingPlan.circulation_finrank_eq (p : PairingPlan) [Fintype p.graph.edgeSet]
    (valid : p.ValidEndpoints) (checked : p.checkSimpleEdges = true)
    (orientation : GraphOrientation p.graph) :
    Module.finrank ℝ orientation.Circulation = p.cycleRank := by
  rw [circulation_finrank orientation, graphCycleRank, p.edgeCount_eq_of_checkSimpleEdges valid checked,
    ← p.componentCount_eq, Nat.card_fin]
  rfl

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.PairingPlan.circulation_finrank_eq
