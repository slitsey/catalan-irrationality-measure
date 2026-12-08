module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseOrder

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

theorem baseUncharged_of_not_cuts (d : Data) (h : d.Admissible) (J : ℝ) {x : ℝ}
    (hx : x∉densityCuts d J) : x∈baseUncharged d := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro hz
    have hp : d.P.eval x=0 := by rw [eval_real] at hz; exact_mod_cast hz
    have hr := (Polynomial.mem_roots (P_polynomial_ne_zero d h)).mpr hp
    exact hx (by simp [densityCuts,hr])
  · intro hh
    exact hx (by simp [densityCuts,hh])
  · intro hh
    exact hx (by simp [densityCuts,hh])

theorem ordered_sample_pattern (n : NumbersAlgebra D) (bs : List (ℝ × ℝ))
    (hcuts : endpoints bs=densityCuts n.data n.J)
    (hspan : ∀ iv∈bs,iv.1≤ iv.2) (hcover : ∀ iv∈n.intervals,iv∈bs)
    {i : ℕ} {q : ℝ} (hbefore : ∀ iv∈bs.take i,iv.2<q)
    (hafter : ∀ iv∈bs.drop i,q< iv.1) :
    q∈gapCell n.data n.certificate n.J (endpoints (bs.take i)) ∧
      endpoints (bs.take i)∈gapPatterns n.data n.certificate n.J ∧ q∉densityCuts n.data n.J := by
  classical
  have hn := sample_not_cut hspan hbefore hafter
  rw [hcuts] at hn
  have hcell := cutCell_of_split hspan (fun iv hi => (hbefore iv hi).le) hafter
  rw [hcuts] at hcell
  have hgap : q∈gapCell n.data n.certificate n.J (endpoints (bs.take i)) := by
    refine ⟨hcell,baseUncharged_of_not_cuts n.data n.admissible n.J hn,?_⟩
    intro iv hi hqi
    have hmem : iv∈bs.take i ∨ iv∈bs.drop i := by
      rw [← List.mem_append,List.take_append_drop]
      exact hcover iv hi
    rcases hmem with hb | ha
    · exact (not_le_of_gt (hbefore iv hb)) hqi.2
    · exact (not_le_of_gt (hafter iv ha)) hqi.1
  refine ⟨hgap,?_,hn⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_,⟨q,hgap⟩⟩
  rw [← hcuts]
  exact prefix_subset bs i

theorem ordered_gap_coverage (n : NumbersAlgebra D) (bs : List (ℝ × ℝ))
    (hcuts : endpoints bs=densityCuts n.data n.J)
    (hspan : ∀ iv∈bs,iv.1≤ iv.2) (horder : bs.Pairwise (fun iv jv => iv.2< jv.1))
    (hkinds : ∀ iv∈bs,iv.1=iv.2 ∨ iv∈n.intervals) :
    ∀ p∈gapPatterns n.data n.certificate n.J,∃ i : Fin (bs.length+1),endpoints (bs.take i.val)=p := by
  classical
  intro p hp
  let q := gapRepresentative n.data n.certificate n.J p
  have hq : q∈gapCell n.data n.certificate n.J p := gapRepresentative_mem n.data n.certificate n.J hp
  have hdich : ∀ iv∈bs,q< iv.1 ∨ iv.2≤q := by
    intro iv hi
    by_cases hh : q< iv.1
    · exact Or.inl hh
    · right
      rcases hkinds iv hi with heq | hband
      · rw [← heq]
        exact le_of_not_gt hh
      · by_contra hr
        exact hq.2.2 iv hband ⟨le_of_not_gt hh,le_of_not_ge hr⟩
  obtain ⟨i,hi,hbefore,hafter⟩ := ordered_split bs hspan horder q hdich
  have hc := cutCell_of_split hspan hbefore hafter
  rw [hcuts] at hc
  have hsubp : p⊆densityCuts n.data n.J := Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1
  have hsub : endpoints (bs.take i)⊆densityCuts n.data n.J := by
    rw [← hcuts]
    exact prefix_subset bs i
  exact ⟨⟨i,by omega⟩,cutCell_pattern_unique hsub hsubp hc hq.1⟩

#print axioms ordered_sample_pattern
#print axioms ordered_gap_coverage

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
