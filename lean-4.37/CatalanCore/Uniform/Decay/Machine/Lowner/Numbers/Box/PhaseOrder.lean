module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseCells

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Set Filter Topology Band

noncomputable def endpoints (bs : List (ℝ × ℝ)) : Finset ℝ :=
  (bs.flatMap (fun iv => [iv.1,iv.2])).toFinset

theorem mem_endpoints {bs : List (ℝ × ℝ)} {x : ℝ} :
    x∈endpoints bs ↔ ∃ iv∈bs,x=iv.1 ∨ x=iv.2 := by
  simp [endpoints,List.mem_flatMap]

theorem endpoints_mono {as bs : List (ℝ × ℝ)} (h : ∀ iv∈as,iv∈bs) : endpoints as⊆endpoints bs := by
  intro x hx
  obtain ⟨iv,hi,hx⟩ := mem_endpoints.mp hx
  exact mem_endpoints.mpr ⟨iv,h iv hi,hx⟩

theorem prefix_subset (bs : List (ℝ × ℝ)) (i : ℕ) : endpoints (bs.take i)⊆endpoints bs :=
  endpoints_mono (fun _ hi => List.mem_of_mem_take hi)

theorem ordered_split (bs : List (ℝ × ℝ))
    (hspan : ∀ iv∈bs,iv.1≤ iv.2) (horder : bs.Pairwise (fun iv jv => iv.2< jv.1))
    (x : ℝ) (hx : ∀ iv∈bs,x< iv.1 ∨ iv.2≤x) :
    ∃ i≤bs.length,(∀ iv∈bs.take i,iv.2≤x) ∧ (∀ iv∈bs.drop i,x< iv.1) := by
  induction bs with
  | nil => exact ⟨0,le_rfl,by simp,by simp⟩
  | cons a bs ih =>
    have ho := List.pairwise_cons.mp horder
    by_cases hxa : x<a.1
    · refine ⟨0,by simp,by simp,?_⟩
      intro iv hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hxa
      · exact hxa.trans_le ((hspan a (by simp)).trans (ho.1 iv hi).le)
    · have hax : a.2≤x := (hx a (by simp)).resolve_left hxa
      obtain ⟨i,hi,hbefore,hafter⟩ := ih (fun iv hiv => hspan iv (by simp [hiv])) ho.2
        (fun iv hiv => hx iv (by simp [hiv]))
      refine ⟨i+1,by simp only [List.length_cons]; omega,?_,?_⟩
      · intro iv hiv
        simp only [List.take_succ_cons,List.mem_cons] at hiv
        rcases hiv with rfl | hiv
        · exact hax
        · exact hbefore iv hiv
      · simpa only [List.drop_succ_cons] using hafter

theorem cutCell_of_split {bs : List (ℝ × ℝ)} {i : ℕ} {x : ℝ}
    (hspan : ∀ iv∈bs,iv.1≤ iv.2)
    (hbefore : ∀ iv∈bs.take i,iv.2≤x) (hafter : ∀ iv∈bs.drop i,x< iv.1) :
    x∈cutCell (endpoints bs) (endpoints (bs.take i)) := by
  intro v hv
  constructor
  · intro hp
    obtain ⟨iv,hi,hv⟩ := mem_endpoints.mp hp
    rcases hv with rfl | rfl
    · exact (hspan iv (List.mem_of_mem_take hi)).trans (hbefore iv hi)
    · exact hbefore iv hi
  · intro hvx
    obtain ⟨iv,hi,hv⟩ := mem_endpoints.mp hv
    have hmem : iv∈bs.take i ∨ iv∈bs.drop i := by
      rw [← List.mem_append,List.take_append_drop]
      exact hi
    rcases hmem with hb | ha
    · exact mem_endpoints.mpr ⟨iv,hb,hv⟩
    · have hlt : x<v := by
        rcases hv with rfl | rfl
        · exact hafter iv ha
        · exact (hafter iv ha).trans_le (hspan iv hi)
      exact (not_le_of_gt hlt hvx).elim

theorem sample_not_cut {bs : List (ℝ × ℝ)} {i : ℕ} {q : ℝ}
    (hspan : ∀ iv∈bs,iv.1≤ iv.2)
    (hbefore : ∀ iv∈bs.take i,iv.2<q) (hafter : ∀ iv∈bs.drop i,q< iv.1) : q∉endpoints bs := by
  intro hq
  obtain ⟨iv,hi,hq⟩ := mem_endpoints.mp hq
  have hmem : iv∈bs.take i ∨ iv∈bs.drop i := by
    rw [← List.mem_append,List.take_append_drop]
    exact hi
  rcases hmem with hb | ha
  · have hlt : iv.2<q := hbefore iv hb
    rcases hq with rfl | rfl <;> linarith [hspan iv hi]
  · have hlt : q< iv.1 := hafter iv ha
    rcases hq with rfl | rfl <;> linarith [hspan iv hi]

#print axioms ordered_split
#print axioms cutCell_of_split

theorem left_le_of_mem_drop {bs : List (ℝ × ℝ)}
    (hspan : ∀ iv∈bs,iv.1≤ iv.2) (horder : bs.Pairwise (fun iv jv => iv.2< jv.1))
    (i : Fin bs.length) {iv : ℝ × ℝ} (hi : iv∈bs.drop i.val) : (bs.get i).1≤ iv.1 := by
  obtain ⟨j,hj,heq⟩ := List.mem_drop_iff_getElem.mp hi
  by_cases hz : j=0
  · have he : bs.get i=iv := by simpa only [hz,Nat.add_zero,List.get_eq_getElem] using heq
    rw [he]
  · have hlt : i<(⟨i.val+j,by omega⟩ : Fin bs.length) := by simp only [Fin.lt_def]; omega
    have hr := horder.rel_get_of_lt hlt
    have hs := hspan (bs.get i) (List.get_mem bs i)
    simpa only [List.get_eq_getElem,heq] using hs.trans hr.le

theorem right_le_of_mem_take {bs : List (ℝ × ℝ)}
    (hspan : ∀ iv∈bs,iv.1≤ iv.2) (horder : bs.Pairwise (fun iv jv => iv.2< jv.1))
    (i : Fin bs.length) {iv : ℝ × ℝ} (hi : iv∈bs.take (i.val+1)) : iv.2≤(bs.get i).2 := by
  obtain ⟨j,hj,heq⟩ := List.mem_take_iff_getElem.mp hi
  by_cases he : j=i.val
  · have hh : bs.get i=iv := by simpa only [he,List.get_eq_getElem] using heq
    rw [hh]
  · have hlt : (⟨j,by omega⟩ : Fin bs.length) < i := by simp only [Fin.lt_def]; omega
    have hr := horder.rel_get_of_lt hlt
    have hs := hspan (bs.get i) (List.get_mem bs i)
    simpa only [List.get_eq_getElem,heq] using hr.le.trans hs

#print axioms left_le_of_mem_drop
#print axioms right_le_of_mem_take

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
