module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PhaseTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Finite

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Nodes
variable {D : ClassDRationalDesign} (n : Numbers D)

 theorem interval_format {iv : ℝ × ℝ} (hi : iv ∈ n.intervals) :
    (n.oldBand=true ∧ iv=n.old) ∨ (n.openedProbe=true ∧ iv=n.probe) := by
  rw [n.interval_layout] at hi
  rcases List.mem_append.mp hi with hl | hr
  · by_cases hb : n.oldBand=true
    · exact Or.inl ⟨hb,by simpa [hb] using hl⟩
    · simp [hb] at hl
  · by_cases hb : n.openedProbe=true
    · exact Or.inr ⟨hb,by simpa [hb] using hr⟩
    · simp [hb] at hr

 theorem bankCut_negative : n.bankCut < 0 := by
  classical
  unfold bankCut
  split_ifs <;> linarith [n.old_negative,n.old_order]

 theorem band_side {iv : ℝ × ℝ} (hi : iv ∈ n.intervals) :
    ((∀ x ∈ Icc iv.1 iv.2, x<n.bankCut) ∧ bandFactor n.J iv=Real.pi⁻¹) ∨
    ((∀ x ∈ Icc iv.1 iv.2, n.bankCut<x) ∧ bandFactor n.J iv= -Real.pi⁻¹) := by
  classical
  rcases n.interval_format hi with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · by_cases he : n.J=n.old.2
    · left
      have hc : n.bankCut=n.old.2/2 := by simp only [bankCut,hb,he,and_self,ite_true]
      refine ⟨?_,?_⟩
      · intro x hx
        rw [hc]
        linarith [hx.2,n.old_negative]
      · have hj : ¬n.J ≤ n.old.1 := by linarith [n.old_simple hb]
        simp only [bandFactor,if_neg hj]
    · right
      have hj : n.J=n.old.1 := n.toNumbersAlgebra.J_cases.resolve_right he
      have hc : n.bankCut=n.old.1-1 := by simp [bankCut,hb,he]
      refine ⟨?_,?_⟩
      · intro x hx
        rw [hc]
        linarith [hx.1]
      · simp only [bandFactor,hj,le_refl,ite_true]
  · right
    refine ⟨?_,?_⟩
    · intro x hx
      exact n.bankCut_negative.trans (n.probe_order.1.trans_le hx.1)
    · have hj : n.J ≤ n.probe.1 := n.toNumbersAlgebra.J_negative.le.trans n.probe_order.1.le
      simp only [bandFactor,if_pos hj]

 theorem physicalPhase_on_band {iv : ℝ × ℝ} (hi : iv ∈ n.intervals) {x : ℝ} (hx : x ∈ Icc iv.1 iv.2) :
    n.physicalPhase x= -(bandFactor n.J iv)*(rawPhase n.data n.toNumbersAlgebra.phase x).im := by
  rcases n.band_side hi with ⟨hs,hf⟩ | ⟨hs,hf⟩
  · rw [physicalPhase,if_pos (hs x hx),hf]
    ring
  · rw [physicalPhase,if_neg (not_lt.mpr (hs x hx).le),hf]
    ring

 theorem physicalPhase_measurable : Measurable n.physicalPhase := by
  have hm := Complex.continuous_im.measurable.comp n.toNumbersAlgebra.phase_trace_measurable
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (hm.neg.div_const _) (hm.div_const _)
 theorem phasePrimitive_derivative {iv : ℝ × ℝ} (hi : iv ∈ n.intervals) {x : ℝ} (hx : x ∈ Icc iv.1 iv.2) :
    HasDerivAt n.phasePrimitive (n.physicalPhase x) x := by
  have hu := n.toNumbersAlgebra.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi hx
  have hd := n.toNumbersAlgebra.potential_im_derivative hu
  rcases n.band_side hi with ⟨hs,hf⟩ | ⟨hs,hf⟩
  · rw [physicalPhase,if_pos (hs x hx)]
    apply (hd.neg.div_const Real.pi).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (hs x hx)] with y hy
    have hh : y<n.bankCut := hy
    simp [phasePrimitive,hh]
  · rw [physicalPhase,if_neg (not_lt.mpr (hs x hx).le)]
    apply (hd.div_const Real.pi).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (hs x hx)] with y hy
    have hh : n.bankCut<y := hy
    simp only [phasePrimitive,if_neg (not_lt.mpr hh.le)]

noncomputable def bands : List Energy.BandBlock := n.intervals.map fun iv =>
  ⟨iv.1,iv.2,1+2*nodeDensity n.data.e iv.1,n.physicalU iv.1⟩

 theorem nodeDensity_nonnegative (e x : ℝ) : 0 ≤ nodeDensity e x := by
  unfold nodeDensity
  split_ifs <;> norm_num

 theorem bands_valid : ∀ B ∈ n.bands, B.lo ≤ B.hi ∧ ContinuousOn n.physicalPhase (Icc B.lo B.hi) ∧
    ∀ x ∈ Icc B.lo B.hi, 0 ≤ B.base-n.physicalPhase x := by
  intro B hB
  obtain ⟨iv,hi,rfl⟩ := List.mem_map.mp hB
  refine ⟨n.interval_order iv hi,?_,?_⟩
  · have hc0 := ((rawPhase_continuousOn n.data n.admissible n.toNumbersAlgebra.phase_spec.1.continuousOn
      n.toNumbersAlgebra.phase_spec.2.1).mono
      (n.toNumbersAlgebra.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi))
    have hc := (Complex.continuous_im.comp_continuousOn hc0).const_mul (-(bandFactor n.J iv))
    exact hc.congr (fun x hx => n.physicalPhase_on_band hi hx)
  · intro x hx
    have hd := n.toNumbersAlgebra.certificate.density_nonnegative n.admissible n.endpoints_uncharged
      n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1 hi (bandFactor_ne_zero n.J iv)
      (n.density_band_ends iv hi).1 (n.density_band_ends iv hi).2 (n.density_critical iv hi) x hx
    rw [n.physicalPhase_on_band hi hx]
    dsimp only [rawDensity] at hd
    linarith [nodeDensity_nonnegative n.data.e iv.1]

 theorem band_level : ∀ B ∈ n.bands, ∀ x ∈ uIcc B.lo B.hi, n.physicalU x=B.level := by
  intro B hB x hx
  obtain ⟨iv,hi,rfl⟩ := List.mem_map.mp hB
  have hxi : x ∈ Icc iv.1 iv.2 := by simpa only [uIcc_of_le (n.interval_order iv hi)] using hx
  have hc := n.toNumbersAlgebra.certificate.rawTrace_constant n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.potential_differentiable
    n.toNumbersAlgebra.phase_spec.2.1 n.toNumbersAlgebra.potential_derivative hi x hxi
  change n.toNumbersAlgebra.U x=n.toNumbersAlgebra.U iv.1 at hc
  change n.physicalU x=n.physicalU iv.1
  rcases n.interval_format hi with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · have hx0 := n.old_zero_interval x hxi
    simp only [physicalU,hx0,n.old_zero,neg_zero,ite_self]
  · have hj0 := n.toNumbersAlgebra.J_negative
    have hxJ : ¬x<n.J := by linarith [hxi.1,n.probe_order.1]
    have hlJ : ¬n.probe.1<n.J := by linarith [n.probe_order.1]
    simpa only [physicalU,if_neg hxJ,if_neg hlJ] using hc

#print axioms bands_valid
#print axioms band_level
#print axioms phasePrimitive_derivative
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
