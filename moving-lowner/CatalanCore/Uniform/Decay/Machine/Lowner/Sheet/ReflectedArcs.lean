module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ReflectedField
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.JumpCongr
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ReflectionJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.BasePhaseGerm

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open scoped ComplexConjugate

 theorem reflectedField_upper_jump {L : AnalyticLeg} {h P : ℂ → ℂ} {t : ℝ}
    (hi : 0 < (L.γ (t : ℂ)).im)
    (hj : GJump L h (fun z => P z-(Real.pi : ℂ)*I) t) :
    GJump L h (reflectedField P) t := by
  apply gJump_congr hj
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with z hz
  exact reflectedField_upper P hz.le

 theorem reflectedField_lower_jump {L : AnalyticLeg} {h P : ℂ → ℂ} {t : ℝ}
    (hi : 0 < (L.γ (t : ℂ)).im)
    (hj : GJump L h (fun z => P z-(Real.pi : ℂ)*I) t) :
    GJump (reflectLeg L) (conjugateFunction h) (reflectedField P) t := by
  apply gJump_congr (gJump_reflect hj)
  have hl : ((reflectLeg L).γ (t : ℂ)).im < 0 := by
    simpa [reflectLeg,conjugateFunction] using neg_neg_of_pos hi
  filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hl] with z hz
  rw [reflectedField_lower P hz]
  simp [conjugateFunction]

 theorem physicalPhase_continuousWithinAt_real (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hxJ : x ≠ J)
    (charges : List (ℝ × ℝ)) (hx : ∀ q ∈ charges, x ≠ q.1) :
    ContinuousWithinAt (physicalTheta L ξ η J (Trace.phase ξ η charges)) upper (x : ℂ) := by
  obtain ⟨E,hE,hv,he⟩ := physicalPhase_real_germ L hη ha hJ hup hxJ charges hx
  change Tendsto _ _ _
  rw [← hv]
  exact hE.continuousAt.continuousWithinAt.congr' he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.reflectedField_upper_jump
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.reflectedField_lower_jump
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalPhase_continuousWithinAt_real
