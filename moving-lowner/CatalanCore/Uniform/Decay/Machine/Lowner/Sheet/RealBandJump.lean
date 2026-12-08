module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealBandPhase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGapJump
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open CatalanCore.Uniform.Decay.Class

 theorem numbersBand_jump {D : ClassDRationalDesign} (n : Numbers D) (L : AnalyticLeg)
    (ha : L.γ 0=(n.data.ξ : ℂ)+(n.data.η : ℂ)*I) (hJ : L.γ 1=(n.J : ℂ))
    (hup : ∀ t∈Ico (0 : ℝ) 1,0<(L.γ (t : ℂ)).im)
    {iv : ℝ × ℝ} (hi : iv∈n.intervals) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    GJump (numbersBandLeg n iv hi).leg (numbersBandLeg n iv hi).density
      (reflectedField (physicalTheta L n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.phase))) t := by
  let B := numbersBandLeg n iv hi
  have hγ : B.leg.γ=realParameter iv.1 iv.2 := rfl
  have hx := realSmoothLeg_arc_real iv.1 iv.2 (numbersBand_strict n hi)
    (show B.leg.γ (t : ℂ)∈(realSmoothLeg iv.1 iv.2 (numbersBand_strict n hi)).arc from ⟨t,ht,rfl⟩)
  have hz : ((B.leg.γ (t : ℂ)).re : ℂ)=B.leg.γ (t : ℂ) := by apply Complex.ext <;> simp [hx.1]
  have hr := numbersBand_regular n hi hx.2
  obtain ⟨E,hE,hval,hgerm⟩ := physicalCover_real_germ L n.data n.admissible ha hJ hup hr.1
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1
    hr.2.1.1 hr.2.1.2.1 hr.2.1.2.2 hr.2.2
  rw [hz] at hE hgerm
  apply realSmooth_reflected_jump_variable B.leg iv.1 iv.2 (numbersBand_strict n hi) hγ ht
    B.density_hol hE hgerm
  · exact fun x hx => numbersBand_phase_continuous n L ha hJ hup hi hx
  · intro r hr
    rw [B.ratio hr]
    exact ofReal_im _
  · intro r hr
    have hx := realSmoothLeg_arc_real iv.1 iv.2 (numbersBand_strict n hi)
      (show B.leg.γ (r : ℂ)∈(realSmoothLeg iv.1 iv.2 (numbersBand_strict n hi)).arc from ⟨r,hr,rfl⟩)
    have hz : ((B.leg.γ (r : ℂ)).re : ℂ)=B.leg.γ (r : ℂ) := by apply Complex.ext <;> simp [hx.1]
    rw [B.ratio hr,ofReal_re]
    have hh := numbersBand_phase_trace n L ha hJ hup hi hx.2
    rw [hz] at hh
    exact hh
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.numbersBand_jump
