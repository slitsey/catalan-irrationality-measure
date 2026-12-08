module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGapPhase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGapTransform
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
 theorem numbersGap_no_cut {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ}
    (hi : iv∈n.gapPairs) {x : ℝ} (hx : x∈Ioo iv.1 iv.2) : x∉Band.densityCuts n.data n.J := by
  intro hh
  rcases (n.gap_pair_properties hi).2.1 x hh with hh|hh <;> linarith [hx.1,hx.2]
 theorem numbersGap_jump {D : ClassDRationalDesign} (n : Numbers D) (L : AnalyticLeg)
    (ha : L.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I) (hJ : L.γ 1=(n.J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im)
    {iv : ℝ × ℝ} (hi : iv∈n.gapPairs) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    GJump (realSmoothLeg iv.1 iv.2 (n.gap_pair_properties hi).1)
      (realGapDensity iv.1 iv.2 (numbersGapSignedWeight n iv))
      (reflectedField (physicalTheta L n.data.ξ n.data.η n.J (Band.continuedPotential n.toNumbersAlgebra.phase))) t := by
  have hreg (x : ℝ) (hx : x∈Ioo iv.1 iv.2) :
      x≠n.J ∧ x∈Band.baseUncharged n.data ∧ ∀ r∈n.data.roots,x≠r := by
    have hn := numbersGap_no_cut n hi hx
    exact ⟨(by intro hh; exact hn (by simp [Band.densityCuts,hh])),
      (n.gap_point_regular hi hx).1,(by intro r hr hh; exact hn (by simp [Band.densityCuts,hh,hr]))⟩
  let R := realSmoothLeg iv.1 iv.2 (n.gap_pair_properties hi).1
  have hγ := realSmoothLeg_arc_real iv.1 iv.2 (n.gap_pair_properties hi).1 (show R.γ (t:ℂ)∈R.arc from ⟨t,ht,rfl⟩)
  have he : (((R.γ (t:ℂ)).re:ℝ):ℂ)=R.γ (t:ℂ) := by apply Complex.ext <;> simp [hγ.1]
  have hr := hreg _ hγ.2
  obtain ⟨E,hE,hval,hgerm⟩ := physicalCover_real_germ L n.data n.admissible ha hJ hup hr.1
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1 hr.2.1.1 hr.2.1.2.1 hr.2.1.2.2 hr.2.2
  rw [he] at hE hgerm
  apply realSmooth_reflected_jump iv.1 iv.2 (n.gap_pair_properties hi).1 ht hE hgerm
  · intro x hx
    have hr := hreg x hx
    exact cover_physical_real_continuous L n.data n.admissible ha hJ hup hr.1
      n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1 hr.2.1.1 hr.2.1.2.1 hr.2.1.2.2 hr.2.2
  · exact fun x hx => numbersGap_phase_trace n L ha hJ hup hi hx
 theorem numbersGapSignedWeight_eq {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ}
    (hi : iv∈n.gapPairs) : numbersGapSignedWeight n iv=n.gapWeight iv-2*Band.nodeDensity n.data.e ((iv.1+iv.2)/2) := by
  have hq : (iv.1+iv.2)/2∈Ioo iv.1 iv.2 := by constructor <;> linarith [(n.gap_pair_properties hi).1]
  unfold numbersGapSignedWeight Numbers.gapWeight
  rw [Band.prospectiveDensity_eq _ _ _ (n.gap_point_regular hi hq).1]
  change 1+Band.sideFactor n.J _*(Band.rawPhase n.data n.toNumbersAlgebra.phase _).im =
    (1+Band.nodeDensity n.data.e _+Band.sideFactor n.J _*(Band.rawPhase n.data n.toNumbersAlgebra.phase _).im)+Band.nodeDensity n.data.e _-2*Band.nodeDensity n.data.e _
  ring
 theorem numbersGap_transform {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ}
    (hi : iv∈n.gapPairs) {z : ℂ} (hz : z∉Complex.ofReal '' Icc iv.1 iv.2) :
    legTransform (realSmoothLeg iv.1 iv.2 (n.gap_pair_properties hi).1)
      (realGapDensity iv.1 iv.2 (numbersGapSignedWeight n iv)) z =
      cauchyTransform (intervalPieceMeasure ⟨n.gapWeight iv,iv.1,iv.2⟩) z-
      cauchyTransform (intervalPieceMeasure ⟨2*Band.nodeDensity n.data.e ((iv.1+iv.2)/2),iv.1,iv.2⟩) z := by
  rw [numbersGapSignedWeight_eq n hi]
  apply realGapDensity_signed_cauchy iv.1 iv.2 _ _ (n.gap_pair_properties hi).1
  · exact add_nonneg (n.density_nonnegative _) (Numbers.nodeDensity_nonnegative _ _)
  · exact Numbers.nodeDensity_nonnegative _ _
  · exact hz
#print axioms numbersGap_jump
#print axioms numbersGapSignedWeight_eq
#print axioms numbersGap_transform
end CatalanCore.Uniform.Decay.Machine.LownerSheet

