module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealCoverGerm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Gaps
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.RegularBoundary
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open CatalanCore.Uniform.Decay.Class
 theorem cover_physical_real_value (L : AnalyticLeg) (d : Data) (hd : d.Admissible) {J x : ℝ}
    (ha : L.γ 0=(d.ξ:ℂ)+(d.η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im) (hxJ : x≠J)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀ w∈upper,Complex.exp (Θ w)=d.phaseExp w)
    (hp : CoverAux.eval d.P (x:ℂ)≠0) (h1 : x≠1) (he : x≠d.e) :
    physicalTheta L d.ξ d.η J (Band.continuedPotential Θ) (x:ℂ)=
      if x<J then -Band.rawPhase d Θ x else Band.rawPhase d Θ x := by
  have hw := Band.rawLift_pos d hd.η_pos x
  have hproj := Band.rawLift_projection d hd.η_pos x
  by_cases hx : x<J
  · rw [if_pos hx,physicalTheta,sheet_real_left L hd.η_pos ha hJ hup hx,rawRealSheet_eq_coordinate]
    rw [show deck (Primitive.w d.ξ d.η x:ℂ)=((-(Band.rawLift d x)⁻¹:ℝ):ℂ) from by simp only [deck,Band.rawLift,Complex.ofReal_neg,Complex.ofReal_inv]]
    change Band.boundaryTrace Θ (-(Band.rawLift d x)⁻¹) = -Band.rawPhase d Θ x
    exact Band.ordinary_phase_boundary_odd d hd hΘ hΘ0 hexp hw.ne'
      (by simpa only [hproj] using hp) (by simpa only [hproj] using h1) (by simpa only [hproj] using he)
  · rw [if_neg hx,physicalTheta,sheet_real_right L hd.η_pos ha hJ hup (lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hxJ)),rawRealSheet_eq_coordinate]
    rfl
 theorem cover_physical_real_continuous (L : AnalyticLeg) (d : Data) (hd : d.Admissible) {J x : ℝ}
    (ha : L.γ 0=(d.ξ:ℂ)+(d.η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im) (hxJ : x≠J)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w∈upper,Complex.exp (Θ w)=d.phaseExp w)
    (hp : CoverAux.eval d.P (x:ℂ)≠0) (h1 : x≠1) (he : x≠d.e)
    (hr : ∀ r∈d.roots,x≠r) :
    ContinuousWithinAt (physicalTheta L d.ξ d.η J (Band.continuedPotential Θ)) upper (x:ℂ) := by
  obtain ⟨E,hE,hval,heq⟩ := physicalCover_real_germ L d hd ha hJ hup hxJ hΘ hexp hp h1 he hr
  apply ContinuousWithinAt.congr_of_eventuallyEq hE.continuousAt.continuousWithinAt heq.symm
  exact hval.symm
noncomputable def numbersGapSignedWeight {D : ClassDRationalDesign} (n : Numbers D) (iv : ℝ × ℝ) : ℝ :=
  1+Band.sideFactor n.J ((iv.1+iv.2)/2)*(Band.rawPhase n.data n.toNumbersAlgebra.phase ((iv.1+iv.2)/2)).im
 theorem numbersGap_phase_trace {D : ClassDRationalDesign} (n : Numbers D) (L : AnalyticLeg)
    (ha : L.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I) (hJ : L.γ 1=(n.J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im)
    {iv : ℝ × ℝ} (hi : iv∈n.gapPairs) {x : ℝ} (hx : x∈Ioo iv.1 iv.2) :
    (physicalTheta L n.data.ξ n.data.η n.J (Band.continuedPotential n.toNumbersAlgebra.phase) (x:ℂ)).im=
      Real.pi*(1-numbersGapSignedWeight n iv) := by
  have hp := (n.gap_point_regular hi hx).1
  have hJcut := (n.gap_pair_properties hi).2.1 n.J (by simp [Band.densityCuts])
  have hxJ : x≠n.J := by rcases hJcut with hh|hh <;> linarith [hx.1,hx.2]
  let q := (iv.1+iv.2)/2
  have hq : q∈Ioo iv.1 iv.2 := by constructor <;> dsimp [q] <;> linarith [(n.gap_pair_properties hi).1]
  have hphase := Band.rawPhase_constant_on_gap n.data n.toNumbersAlgebra.certificate n.admissible
    n.toNumbersAlgebra.phase_spec.1.continuousOn n.toNumbersAlgebra.phase_spec.2.1
    (convex_Ioo iv.1 iv.2).isPreconnected (fun y hy => (n.gap_point_regular hi hy).1)
    (fun y hy bv hb hyo => (n.gap_point_regular hi hy).2 bv hb ⟨hyo.1.le,hyo.2.le⟩) hq x hx
  rw [cover_physical_real_value L n.data n.admissible ha hJ hup hxJ n.toNumbersAlgebra.phase_spec.1
    n.toNumbersAlgebra.phase_spec.2.2.1 n.toNumbersAlgebra.phase_spec.2.1 hp.1 hp.2.1 hp.2.2]
  rcases hJcut with hl|hr
  · have hqx : ¬q<n.J := by linarith [hq.1]
    have hxx : ¬x<n.J := by linarith [hx.1]
    simp only [if_neg hxx]
    rw [hphase]
    change (Band.rawPhase n.data n.toNumbersAlgebra.phase q).im=Real.pi*(1-(1+Band.sideFactor n.J q*(Band.rawPhase n.data n.toNumbersAlgebra.phase q).im))
    rw [Band.sideFactor,if_neg hqx]
    field_simp
    ring
  · have hqx : q<n.J := by linarith [hq.2]
    have hxx : x<n.J := by linarith [hx.2]
    simp only [if_pos hxx,Complex.neg_im]
    rw [hphase]
    change -(Band.rawPhase n.data n.toNumbersAlgebra.phase q).im=Real.pi*(1-(1+Band.sideFactor n.J q*(Band.rawPhase n.data n.toNumbersAlgebra.phase q).im))
    rw [Band.sideFactor,if_pos hqx]
    field_simp
    ring
#print axioms numbersGap_phase_trace
end CatalanCore.Uniform.Decay.Machine.LownerSheet



