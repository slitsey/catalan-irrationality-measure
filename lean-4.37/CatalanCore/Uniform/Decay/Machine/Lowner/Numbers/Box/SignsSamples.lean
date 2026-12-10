module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsExpressions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.TraceSignsCertificate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
open Set Filter Topology Complex Polynomial CoverAux Band SolveAux
open CatalanCore.Uniform.Decay.CurveSign

/-- A finite interleaving list includes both unbounded cells. -/
inductive SampleChain : List ℝ → List ℝ → Prop where
  | nil (q : ℝ) : SampleChain [] [q]
  | cons (c q : ℝ) (cs qs : List ℝ) (hl : q<c)
      (hcs : ∀r∈cs,c<r) (hqs : ∀r∈qs,c<r) (tail : SampleChain cs qs) :
      SampleChain (c::cs) (q::qs)

 theorem SampleChain.complete {cs qs : List ℝ} (h : SampleChain cs qs) {x : ℝ} (hx : x∉cs) :
    ∃ q∈qs,q∉cs ∧ ∀ c∈cs,c≤x ↔ c≤q := by
  induction h with
  | nil q => exact ⟨q,by simp,by simp,by simp⟩
  | cons c q cs qs hl hcs hqs htail ih =>
    have hxn : x≠c := fun hh => hx (by simp [hh])
    have hxt : x∉cs := fun hh => hx (List.mem_cons_of_mem _ hh)
    by_cases hxc : x<c
    · refine ⟨q,by simp,?_,?_⟩
      · intro hq
        rcases List.mem_cons.mp hq with he|he
        · exact (ne_of_lt hl) he
        · exact not_lt_of_ge hl.le (hcs q he)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact iff_of_false (not_le.mpr hxc) (not_le.mpr hl)
        · exact iff_of_false (not_le.mpr (hxc.trans (hcs r hr))) (not_le.mpr (hl.trans (hcs r hr)))
    · obtain ⟨v,hv,hvn,hcomp⟩ := ih hxt
      have hcx : c<x := lt_of_le_of_ne (le_of_not_gt hxc) (Ne.symm hxn)
      refine ⟨v,List.mem_cons_of_mem q hv,?_,?_⟩
      · intro hh
        rcases List.mem_cons.mp hh with he|he
        · exact (ne_of_gt (hqs v hv)) he
        · exact hvn he
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact iff_of_true hcx.le (hqs v hv).le
        · exact hcomp r hr

 def sampleChainCheck {n : ℕ} : List (Scalar n) → List (Scalar n) → (Fin n→ℚ) → (Fin n→ℚ) → Bool
  | [],[_],_,_ => true
  | c::cs,q::qs,lo,hi => scalarCheck .positive (.add c (.neg q)) lo hi &&
      cs.all (fun r => scalarCheck .positive (.add r (.neg c)) lo hi) &&
      qs.all (fun r => scalarCheck .positive (.add r (.neg c)) lo hi) && sampleChainCheck cs qs lo hi
  | _,_,_,_ => false
 theorem sampleChainCheck_sound {n : ℕ} (cs qs : List (Scalar n)) (lo hi : Fin n→ℚ)
    {x : Fin n→ℝ} (hx : InBox lo hi x) (hc : sampleChainCheck cs qs lo hi=true) :
    SampleChain (cs.map (fun c => c.eval x)) (qs.map (fun q => q.eval x)) := by
  induction cs generalizing qs with
  | nil =>
    cases qs with
    | nil => simp [sampleChainCheck] at hc
    | cons q qs =>
      cases qs with
      | nil => exact SampleChain.nil (q.eval x)
      | cons r rs => simp [sampleChainCheck] at hc
  | cons c cs ih =>
    cases qs with
    | nil => simp [sampleChainCheck] at hc
    | cons q qs =>
      have hh : ((scalarCheck .positive (.add c (.neg q)) lo hi=true ∧
          cs.all (fun r => scalarCheck .positive (.add r (.neg c)) lo hi)=true) ∧
          qs.all (fun r => scalarCheck .positive (.add r (.neg c)) lo hi)=true) ∧ sampleChainCheck cs qs lo hi=true := by
        simpa only [sampleChainCheck,Bool.and_eq_true] using hc
      apply SampleChain.cons _ _ _ _ _ _ _ (ih qs hh.2)
      · have h := scalarCheck_sound .positive (.add c (.neg q)) lo hi hx hh.1.1.1
        change 0<c.eval x+ -q.eval x at h
        linarith
      · intro r hr
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
        have h := scalarCheck_sound .positive (.add e (.neg c)) lo hi hx (List.all_eq_true.mp hh.1.1.2 e he)
        change 0<e.eval x+ -c.eval x at h
        linarith
      · intro r hr
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
        have h := scalarCheck_sound .positive (.add e (.neg c)) lo hi hx (List.all_eq_true.mp hh.1.2 e he)
        change 0<e.eval x+ -c.eval x at h
        linarith

 theorem certificate_of_sample_chain {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (n : NumbersAlgebra D) {cs qs : List ℝ} (hchain : SampleChain cs qs)
    (hcuts : ∀ r : ℝ,r∈NumbersAlgebra.TraceSigns.cuts n ↔ r∈cs)
    (hs : ∀ q∈qs,(∀ iv∈n.intervals,q∉Icc iv.1 iv.2) →
      (q<n.probe.1 → 0<NumbersAlgebra.TraceSigns.radicalProduct n.data q) ∧
      (n.probe.2<q → NumbersAlgebra.TraceSigns.radicalProduct n.data q<0)) :
    NumbersAlgebra.TraceSigns.Certificate n := by
  classical
  intro p hp
  obtain ⟨x,hxp⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨q,hq,hqn,hcmp⟩ := hchain.complete (fun h => hxp.2 ((hcuts x).mpr h))
  refine ⟨q,⟨?_,fun h => hqn ((hcuts q).mp h)⟩,hs q hq⟩
  intro r hr
  exact (hxp.1 r hr).trans (hcmp r ((hcuts r).mp hr))

 theorem trace_openCell_isOpen (cuts p : Finset ℝ) : IsOpen (NumbersAlgebra.TraceSigns.openCell cuts p) := by
  classical
  have he : NumbersAlgebra.TraceSigns.openCell cuts p=⋂r∈cuts,if r∈p then Ioi r else Iio r := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro hx r hr
      have hn : x≠r := by intro hh; exact hx.2 (hh ▸ hr)
      by_cases hp : r∈p
      · simpa only [if_pos hp,mem_Ioi] using lt_of_le_of_ne ((hx.1 r hr).mp hp) (Ne.symm hn)
      · simpa only [if_neg hp,mem_Iio] using lt_of_not_ge (fun hh => hp ((hx.1 r hr).mpr hh))
    · intro hx
      refine ⟨?_,?_⟩
      · intro r hr
        by_cases hp : r∈p
        · have hh : r<x := by simpa only [if_pos hp,mem_Ioi] using hx r hr
          exact iff_of_true hp hh.le
        · have hh : x<r := by simpa only [if_neg hp,mem_Iio] using hx r hr
          exact iff_of_false hp (not_le.mpr hh)
      · intro hh
        have hx' := hx x hh
        by_cases hp : x∈p <;> simp [hp] at hx'
  rw [he]
  apply isOpen_biInter_finset
  intro r hr
  split_ifs
  · exact isOpen_Ioi
  · exact isOpen_Iio

/-- Extra algebraic cuts are harmless; the box table need only include every
actual trace cut. Completeness follows from openness and finite avoidance. -/
 theorem certificate_of_sample_chain_superset {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (n : NumbersAlgebra D) {cs qs : List ℝ} (hchain : SampleChain cs qs)
    (hcuts : ∀r∈NumbersAlgebra.TraceSigns.cuts n,r∈cs)
    (hs : ∀ q∈qs,(∀ iv∈n.intervals,q∉Icc iv.1 iv.2) →
      (q<n.probe.1 → 0<NumbersAlgebra.TraceSigns.radicalProduct n.data q) ∧
      (n.probe.2<q → NumbersAlgebra.TraceSigns.radicalProduct n.data q<0)) :
    NumbersAlgebra.TraceSigns.Certificate n := by
  classical
  intro p hp
  have hne := (Finset.mem_filter.mp hp).2
  have hd : Dense ((univ : Set ℝ) \ (cs.toFinset : Set ℝ)) := dense_univ.sdiff_finite cs.toFinset.finite_toSet
  obtain ⟨x,hxp,hxoff⟩ := hd.inter_open_nonempty _ (trace_openCell_isOpen _ _) hne
  have hxn : x∉cs := by
    intro hh
    exact hxoff.2 (List.mem_toFinset.mpr hh)
  obtain ⟨q,hq,hqn,hcmp⟩ := hchain.complete hxn
  refine ⟨q,⟨?_,fun hh => hqn (hcuts q hh)⟩,hs q hq⟩
  intro r hr
  exact (hxp.1 r hr).trans (hcmp r (hcuts r hr))
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.sampleChainCheck_sound
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.certificate_of_sample_chain
