module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealBandNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGapExterior
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open CatalanCore.Uniform.Decay.Class

 theorem numbersBand_regular {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ}
    (hi : iv∈n.intervals) {x : ℝ} (hx : x∈Ioo iv.1 iv.2) :
    x≠n.J ∧ x∈Band.baseUncharged n.data ∧ ∀ r∈n.data.roots,x≠r := by
  have hn := n.no_cut_in_band hi hx
  exact ⟨(by intro hh; exact hn (by simp [Band.densityCuts,hh])),
    n.toNumbersAlgebra.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi (Ioo_subset_Icc_self hx),
    (by intro r hr hh; exact hn (by simp [Band.densityCuts,hh,hr]))⟩

 theorem numbersBand_phase_trace {D : ClassDRationalDesign} (n : Numbers D) (L : AnalyticLeg)
    (ha : L.γ 0=(n.data.ξ : ℂ)+(n.data.η : ℂ)*I) (hJ : L.γ 1=(n.J : ℂ))
    (hup : ∀ t∈Ico (0 : ℝ) 1,0<(L.γ (t : ℂ)).im)
    {iv : ℝ × ℝ} (hi : iv∈n.intervals) {x : ℝ} (hx : x∈Ioo iv.1 iv.2) :
    (physicalTheta L n.data.ξ n.data.η n.J (Band.continuedPotential n.toNumbersAlgebra.phase) (x : ℂ)).im=
      Real.pi*(1-Band.rawDensity n.data n.toNumbersAlgebra.phase 1 (Band.bandFactor n.J iv) x) := by
  have hr := numbersBand_regular n hi hx
  rw [cover_physical_im_density L n.data n.admissible ha hJ hup hr.1
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.2.1
    n.toNumbersAlgebra.phase_spec.2.1 hr.2.1,
    Band.prospectiveDensity_eq _ _ _ hr.2.1,
    Band.sideFactor_on_band (n.toNumbersAlgebra.J_outside iv hi) hx]
  dsimp only [Band.rawDensity]
  ring

 theorem numbersBand_phase_continuous {D : ClassDRationalDesign} (n : Numbers D) (L : AnalyticLeg)
    (ha : L.γ 0=(n.data.ξ : ℂ)+(n.data.η : ℂ)*I) (hJ : L.γ 1=(n.J : ℂ))
    (hup : ∀ t∈Ico (0 : ℝ) 1,0<(L.γ (t : ℂ)).im)
    {iv : ℝ × ℝ} (hi : iv∈n.intervals) {x : ℝ} (hx : x∈Ioo iv.1 iv.2) :
    ContinuousWithinAt (physicalTheta L n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase)) upper (x : ℂ) := by
  have hr := numbersBand_regular n hi hx
  exact cover_physical_real_continuous L n.data n.admissible ha hJ hup hr.1
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1
    hr.2.1.1 hr.2.1.2.1 hr.2.1.2.2 hr.2.2
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.numbersBand_phase_trace
