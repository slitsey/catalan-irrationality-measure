module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseGeometry

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Complex Set Filter Topology Polynomial CoverAux Band NumbersAlgebra.PhaseChain
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

/-- Compilation of one checked cut step. The row supplies no Derivation. -/
theorem compile_step (n : NumbersAlgebra D) {g h : Finset ℝ} {iv : ℝ × ℝ} {e : Event}
    (hg : g∈gapPatterns n.data n.certificate n.J) (hh : h∈gapPatterns n.data n.certificate n.J)
    (hf : StepFacts n g h iv e) {k l : ℤ} (hc : e.check k l=true)
    (previous : Derivation n (.gap g k)) :
    Derivation n (.gap h l) ∧ (e.isBand=true → Nonempty (BandEvidence n iv)) := by
  cases hf with
  | charge m pole a R ha hE hR hs hl hr =>
    have heq : l=k-(if pole then -(m : ℤ) else (m : ℤ)) := of_decide_eq_true hc
    refine ⟨?_,?_⟩
    · rw [heq]
      exact Derivation.charge g h k a m R pole previous hg hh ha hE hR hs hl hr
    · intro hb
      simp only [Event.isBand,Bool.false_eq_true] at hb
  | ordinary a hu hl hr =>
    have heq : l=k := of_decide_eq_true hc
    refine ⟨?_,?_⟩
    · rw [heq]
      exact Derivation.gapFromPoint h k a (Derivation.pointFromGap g k a previous hl hu) hh hr hu
    · intro hb
      simp only [Event.isBand,Bool.false_eq_true] at hb
  | band a up top A right AL AR sL sR old selected t hi ht hl hr hs hz hp hA hside hAL hAR hSL hSR hold hselected =>
    have hchecks : k=2*a ∧ l=2*stripEnd (stripLower a up) top ∧
        0≤bandCode A right (stripLower a up) ∧ 0≤bandCode A right (stripLower a up+1) ∧
        0≤pointCode AL sL k ∧ 0≤pointCode AR sR l ∧
        (old=true → if selected then 0≤stripLower a up else stripLower a up<0) :=
      of_decide_eq_true hc
    obtain ⟨hk,hlcode,hd0,hd1,he0,he1,hmark⟩ := hchecks
    have hlr := NumbersAlgebra.PhaseChain.interval_positive n hi
    have hu := n.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi
    have huL := hu (left_mem_Icc.mpr hlr.le)
    have huR := hu (right_mem_Icc.mpr hlr.le)
    have hleft : Derivation n (.point iv.1 k) := Derivation.pointFromGap g k iv.1 previous hl huL
    have hleft' : Derivation n (.point iv.1 (2*a)) := by simpa only [hk] using hleft
    have hband : Derivation n (.band iv (stripLower a up)) :=
      Derivation.bandFromPoint iv iv.1 t a up hleft' hi hlr (left_mem_Icc.mpr hlr.le) ht hs
    have hright' : Derivation n (.point iv.2 (2*stripEnd (stripLower a up) top)) :=
      Derivation.pointFromBand iv iv.2 (stripLower a up) top hband hi hlr
        (right_mem_Icc.mpr hlr.le) hz hp
    have hright : Derivation n (.point iv.2 l) := by simpa only [hlcode] using hright'
    refine ⟨Derivation.gapFromPoint h l iv.2 hright hh hr huR,fun _ => ⟨{
      lower := stripLower a up
      band := hband
      low_density := ?_
      high_density := ?_
      left_label := k
      right_label := l
      left_point := hleft
      right_point := hright
      left_density := ?_
      right_density := ?_
      marking := ?_ }⟩⟩
    · have hv : (0 : ℝ)≤(bandCode A right (stripLower a up) : ℚ) := by exact_mod_cast hd0
      rw [bandCode_cast,hA,hside] at hv
      exact hv
    · have hv : (0 : ℝ)≤(bandCode A right (stripLower a up+1) : ℚ) := by exact_mod_cast hd1
      rw [bandCode_cast,hA,hside] at hv
      exact hv
    · have hv : (0 : ℝ)≤(pointCode AL sL k : ℚ) := by exact_mod_cast he0
      rw [pointCode_cast,hAL,hSL] at hv
      exact hv
    · have hv : (0 : ℝ)≤(pointCode AR sR l : ℚ) := by exact_mod_cast he1
      rw [pointCode_cast,hAR,hSR] at hv
      exact hv
    · intro hb hiv
      have ho : old=true := hold.mpr ⟨hb,hiv⟩
      have hm := hmark ho
      have hsel := hselected ho
      cases selected with
      | false => exact Or.inl ⟨hm,by simpa [hiv] using hsel⟩
      | true => exact Or.inr ⟨hm,by simpa [hiv] using hsel⟩

#print axioms compile_step

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
