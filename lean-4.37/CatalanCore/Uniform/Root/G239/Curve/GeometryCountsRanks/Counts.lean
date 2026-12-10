module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.RegularTransport
public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.NamedCounts

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxErrors 10
namespace CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
open Set
open CatalanCore.Uniform.Root.G239.Curve

 def SameStrictSide (a x y : ℝ) : Prop := (x<a ∧ y<a) ∨ (a<x ∧ a<y)

 theorem sameStrictSide_segment {a x y z : ℝ} (h : SameStrictSide a x y)
    (hz : z∈uIcc x y) : z≠a := by
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at hz
    rcases h with h | h <;> intro he <;> subst z <;> linarith [hz.1,hz.2,h.1,h.2]
  · rw [uIcc_of_ge hyx] at hz
    rcases h with h | h <;> intro he <;> subst z <;> linarith [hz.1,hz.2,h.1,h.2]

noncomputable def countAnchorIndex (I : Fin 9) (x ca : ℝ) : Fin 11 :=
  ⟨if I.val<3 then I.val else if I.val=3 then (if x<0 then 3 else 4)
    else if I.val=4 then (if x<ca then 5 else 6) else I.val+2,by split_ifs <;> omega⟩

 theorem countAnchor_sides (t : NodeParameter) (I : Fin 9) (x : ℝ)
    (hx : x∈(geometryEnds t).interval I) (h0 : x≠0) (hca : x≠(familyData t).ca) :
    let y := familyNamedTau (countAnchorIndex I x (familyData t).ca)
    SameStrictSide 0 x y ∧ SameStrictSide 1 x y ∧ SameStrictSide (-1) x y ∧
      SameStrictSide (familyData t).ca x y ∧ ∀ i : Fin 6, SameStrictSide (branchRoot t i) x y := by
  have hb0 := branchRoot_bracket t 0
  have hb1 := branchRoot_bracket t 1
  have hb2 := branchRoot_bracket t 2
  have hb3 := branchRoot_bracket t 3
  have hb4 := branchRoot_bracket t 4
  have hb5 := branchRoot_bracket t 5
  obtain ⟨hcal,hcau⟩ := familyData_ca_bounds t
  norm_num [familyBranchLower,familyBranchUpper] at hb0 hb1 hb2 hb3 hb4 hb5
  fin_cases I <;> simp [CatalanCore.Uniform.Decay.Machine.RH.Ends.interval,geometryEnds] at hx
  all_goals rcases lt_or_gt_of_ne h0 with hn | hn
  all_goals rcases lt_or_gt_of_ne hca with hc | hc
  all_goals norm_num [countAnchorIndex,hn,hc,not_lt_of_ge hn.le,not_lt_of_ge hc.le,familyNamedTau]
  all_goals refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first | (intro i; fin_cases i) | skip
  all_goals try first
    | change SameStrictSide (branchRoot t 0) x _
    | change SameStrictSide (branchRoot t 1) x _
    | change SameStrictSide (branchRoot t 2) x _
    | change SameStrictSide (branchRoot t 3) x _
    | change SameStrictSide (branchRoot t 4) x _
    | change SameStrictSide (branchRoot t 5) x _
  all_goals first
    | (left; constructor <;> linarith)
    | (right; constructor <;> linarith)

 theorem countAnchor_count (I : Fin 9) (x ca : ℝ) :
    familyNamedCount (countAnchorIndex I x ca)=(![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I := by
  fin_cases I <;> by_cases hn : x<0 <;> by_cases hc : x<ca <;>
    norm_num [countAnchorIndex,hn,hc,familyNamedCount]

 theorem family_real_root_counts (t : NodeParameter) (I : Fin 9) (x : ℝ)
    (hx : x∈(geometryEnds t).interval I) (h0 : x≠0) (hca : x≠(familyData t).ca) :
    Set.ncard {r : ℝ | (familyData t).G r x=0}=(![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I := by
  let j := countAnchorIndex I x (familyData t).ca
  let y := familyNamedTau j
  obtain ⟨hs0,hs1,hsm,hsca,hsb⟩ := countAnchor_sides t I x hx h0 hca
  have he := real_count_transport t (convex_uIcc x y)
    (fun z hz => sameStrictSide_segment hs0 hz)
    (fun z hz => sameStrictSide_segment hs1 hz)
    (fun z hz => sameStrictSide_segment hsm hz)
    (fun z hz => sameStrictSide_segment hsca hz)
    (fun z hz i => sameStrictSide_segment (hsb i) hz)
    (show x∈uIcc x y from left_mem_uIcc) (show y∈uIcc x y from right_mem_uIcc)
  exact he.trans ((named_physical_count t j).trans (countAnchor_count I x (familyData t).ca))

#print axioms family_real_root_counts
end CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof





