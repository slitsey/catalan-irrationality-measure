module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseSource

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Complex Set Filter Topology Polynomial CoverAux Band NumbersAlgebra.PhaseChain
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

theorem OrderedFacts.sample_pattern (n : NumbersAlgebra D) {bs : List (ℝ × ℝ)} {p : Plan bs.length}
    (h : OrderedFacts n bs p) (i : Fin (bs.length+1)) :
    h.samples i∈gapCell n.data n.certificate n.J (endpoints (bs.take i.val)) ∧
      endpoints (bs.take i.val)∈gapPatterns n.data n.certificate n.J ∧
      h.samples i∉densityCuts n.data n.J :=
  ordered_sample_pattern n bs h.cut_set (h.span n) h.bands_mem (h.before i) (h.after i)

theorem OrderedFacts.incoming (n : NumbersAlgebra D) {bs : List (ℝ × ℝ)} {p : Plan bs.length}
    (h : OrderedFacts n bs p) (i : Fin bs.length) :
    (∀ᶠ x in 𝓝[<] (bs.get i).1,x∈gapCell n.data n.certificate n.J (endpoints (bs.take i.val))) ∧
      (bs.get i).1∈closure (gapCell n.data n.certificate n.J (endpoints (bs.take i.val))) := by
  have hmem : bs.get i∈bs.drop i.val := by
    apply List.mem_drop_iff_getElem.mpr
    exact ⟨0,by omega,by simp only [Nat.add_zero,List.get_eq_getElem]⟩
  apply gap_left_geometry n.data n.certificate n.admissible n.J (h.sample_pattern n i.castSucc).1
    (h.after i.castSucc _ hmem)
  intro v hv
  rw [← h.cut_set] at hv
  obtain ⟨iv,hi,hv⟩ := mem_endpoints.mp hv
  have hcases : iv∈bs.take i.val ∨ iv∈bs.drop i.val := by
    rw [← List.mem_append,List.take_append_drop]
    exact hi
  rcases hcases with hb | ha
  · left
    have hs := h.before i.castSucc iv hb
    rcases hv with rfl | rfl <;> linarith [(h.span n) iv hi]
  · right
    have hs := left_le_of_mem_drop (h.span n) h.order i ha
    rcases hv with rfl | rfl <;> linarith [(h.span n) iv hi]

theorem OrderedFacts.outgoing (n : NumbersAlgebra D) {bs : List (ℝ × ℝ)} {p : Plan bs.length}
    (h : OrderedFacts n bs p) (i : Fin bs.length) :
    (∀ᶠ x in 𝓝[>] (bs.get i).2,x∈gapCell n.data n.certificate n.J (endpoints (bs.take (i.val+1)))) ∧
      (bs.get i).2∈closure (gapCell n.data n.certificate n.J (endpoints (bs.take (i.val+1)))) := by
  have hmem : bs.get i∈bs.take (i.val+1) := by
    apply List.mem_take_iff_getElem.mpr
    exact ⟨i.val,by omega,rfl⟩
  apply gap_right_geometry n.data n.certificate n.admissible n.J
    (h.sample_pattern n i.succ).1 (h.sample_pattern n i.succ).2.2 (h.before i.succ _ hmem)
  intro v hv
  rw [← h.cut_set] at hv
  obtain ⟨iv,hi,hv⟩ := mem_endpoints.mp hv
  have hcases : iv∈bs.take (i.val+1) ∨ iv∈bs.drop (i.val+1) := by
    rw [← List.mem_append,List.take_append_drop]
    exact hi
  rcases hcases with hb | ha
  · left
    have hs := right_le_of_mem_take (h.span n) h.order i hb
    rcases hv with rfl | rfl <;> linarith [(h.span n) iv hi]
  · right
    have hs := h.after i.succ iv ha
    rcases hv with rfl | rfl <;> linarith [(h.span n) iv hi]

/-- Finite ordered coordinate facts generate all gap sets, coverage and closure
proofs; a row never names a gap pattern or writes a phase derivation. -/
noncomputable def geometry_of_ordered_cuts (n : NumbersAlgebra D) {bs : List (ℝ × ℝ)}
    {p : Plan bs.length} (h : OrderedFacts n bs p) : Geometry n p := by
  classical
  refine {
    gaps := fun i => endpoints (bs.take i.val)
    bands := bs.get
    samples := h.samples
    gap_valid := fun i => (h.sample_pattern n i).2.1
    sample_mem := fun i => (h.sample_pattern n i).1
    baseline := h.baseline
    side := h.side
    left_tail := ?_
    steps := fun i => (h.cuts i).to_step n h.e_ge_one (h.incoming n i) (h.outgoing n i)
    cover_gaps := ordered_gap_coverage n bs h.cut_set (h.span n) h.order ?_
    cover_bands := ?_
    e_ge_one := h.e_ge_one
    taylorCoefficients := h.taylorCoefficients
    taylor_identity := h.taylor_identity
    taylor_enclosed := h.taylor_enclosed }
  · apply gap_left_tail n.data n.certificate n.admissible n.J (h.sample_pattern n 0).1
    intro v hv
    rw [← h.cut_set] at hv
    obtain ⟨iv,hi,hv⟩ := mem_endpoints.mp hv
    have hs : h.samples 0< iv.1 := h.after 0 iv (by simpa using hi)
    rcases hv with rfl | rfl <;> linarith [(h.span n) iv hi]
  · intro iv hi
    obtain ⟨i,heq⟩ := List.mem_iff_get.mp hi
    rw [← heq]
    exact (h.cuts i).kind n
  · intro iv hi
    obtain ⟨i,heq⟩ := List.mem_iff_get.mp (h.bands_mem iv hi)
    exact ⟨i,(h.cuts i).isBand n (by simpa only [heq] using hi),heq⟩

noncomputable def certificate_of_ordered_check (n : NumbersAlgebra D) {bs : List (ℝ × ℝ)}
    {p : Plan bs.length} (h : OrderedFacts n bs p) (hc : p.check=true) :
    NumbersAlgebra.PhaseChain.Certificate n := certificate_of_check n p (geometry_of_ordered_cuts n h) hc

theorem phase_fields_of_ordered_check (n : NumbersAlgebra D) {bs : List (ℝ × ℝ)}
    {p : Plan bs.length} (h : OrderedFacts n bs p) (hc : p.check=true)
    (hm : n.phaseValue=(Real.pi : ℂ)*I) : NumbersAlgebra.PhaseChain.Fields n :=
  n.phase_fields hm (certificate_of_ordered_check n h hc)

#print axioms geometry_of_ordered_cuts
#print axioms certificate_of_ordered_check
#print axioms phase_fields_of_ordered_check

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
