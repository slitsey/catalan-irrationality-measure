module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.InfinityLimits.Sheet
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PrimitiveInfinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Primitive
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

 theorem ratioInfinity_eq_ne (ξ η x : ℝ) (hη : 0<η) {ζ : ℂ} (hζ : ζ≠0)
    (hd : 1-(Primitive.w ξ η x:ℂ)⁻¹*ζ≠0) :
    Trace.ratio ξ η x (deck ζ)=ratioInfinity ξ η x ζ := by
  let a : ℂ := (Primitive.w ξ η x:ℂ)
  have ha : a≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Primitive.w_positive ξ η x hη))
  have hm : (-ζ⁻¹+a⁻¹)*(-ζ)=1-a⁻¹*ζ := by field_simp;ring
  have hd' : -ζ⁻¹+a⁻¹≠0 := by
    intro he
    apply hd
    change 1-a⁻¹*ζ=0
    rw [←hm,he,zero_mul]
  change (-ζ⁻¹-a)/(-ζ⁻¹+a⁻¹)=(1+a*ζ)/(1-a⁻¹*ζ)
  apply (div_eq_div_iff hd' hd).mpr
  dsimp only [a] at *
  field_simp
  <;> ring

 theorem phaseInfinity_eq_eventually (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η) :
    ∀ᶠ ζ : ℂ in 𝓝 0,ζ≠0 → phaseInfinity ξ η charges ζ=
      Trace.phase ξ η charges (deck ζ)-(Real.pi:ℂ)*I := by
  have hAll : ∀ᶠ ζ : ℂ in 𝓝 0,∀ q∈charges,1-(Primitive.w ξ η q.1:ℂ)⁻¹*ζ≠0 := by
    induction charges with
    | nil => simp
    | cons q qs ih =>
      have hq : ∀ᶠ ζ : ℂ in 𝓝 0,1-(Primitive.w ξ η q.1:ℂ)⁻¹*ζ≠0 :=
        (isOpen_ne.preimage (by fun_prop : Continuous (fun ζ : ℂ=>1-(Primitive.w ξ η q.1:ℂ)⁻¹*ζ))).mem_nhds (by simp)
      filter_upwards [hq,ih] with ζ hq hqs r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hq
      · exact hqs r hr
  filter_upwards [hAll] with ζ hden hζ
  unfold phaseInfinity Trace.phase
  simp only [add_sub_cancel_left]
  congr 1
  apply List.map_congr_left
  intro q hq
  rw [ratioInfinity_eq_ne ξ η q.1 hη hζ (hden q hq)]

noncomputable def infinityCoordinate (L : AnalyticLeg) (ξ η J : ℝ) (z : ℂ) : ℂ := deck (sheet L ξ η J z)

 theorem infinityCoordinate_tendsto (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l,0≤(z i).im) :
    Tendsto (fun i=>infinityCoordinate L ξ η J (z i)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [infinityCoordinate,deck,norm_neg,norm_inv,Function.comp_def] using
    tendsto_inv_atTop_zero.comp (sheet_norm_tendsto_closed L ξ J hη hz hup)

 theorem infinityCoordinate_ne_eventually (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l,0≤(z i).im) :
    ∀ᶠ i in l,infinityCoordinate L ξ η J (z i)≠0 := by
  filter_upwards [(sheet_norm_tendsto_closed L ξ J hη hz hup).eventually (eventually_gt_atTop 0)] with i hi
  change -(sheet L ξ η J (z i))⁻¹≠0
  exact neg_ne_zero.mpr (inv_ne_zero (norm_pos_iff.mp hi))

 theorem scaled_infinityCoordinate_tendsto (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l,0≤(z i).im) :
    Tendsto (fun i=>z i*infinityCoordinate L ξ η J (z i)) l (𝓝 (-((2/(η:ℂ))⁻¹))) := by
  have he : (2/(η:ℂ))≠0 := div_ne_zero (by norm_num) (by exact_mod_cast hη.ne')
  have hh := ((sheet_ratio_tendsto_closed L ξ J hη hz hup).inv₀ he).neg
  apply hh.congr'
  exact Eventually.of_forall fun i=>by
    dsimp only [infinityCoordinate,deck]
    rw [inv_div]
    ring

noncomputable def phaseSlopeInfinity (ξ η : ℝ) (charges : List (ℝ × ℝ)) : ℂ → ℂ :=
  dslope (phaseInfinity ξ η charges) 0

 theorem phaseSlopeInfinity_analyticAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    AnalyticAt ℂ (phaseSlopeInfinity ξ η charges) 0 := (phaseInfinity_analyticAt ξ η charges).dslope 0

 theorem phaseSlopeInfinity_zero (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η)
    (hR : Primitive.radicalMoment ξ η charges=0) : phaseSlopeInfinity ξ η charges 0=0 := by
  rw [phaseSlopeInfinity,dslope_same,(phaseInfinity_hasDerivAt ξ η charges hη).deriv,hR]
  simp

 theorem phaseSlopeInfinity_eq (ξ η : ℝ) (charges : List (ℝ × ℝ)) {ζ : ℂ} (hζ : ζ≠0) :
    phaseSlopeInfinity ξ η charges ζ=phaseInfinity ξ η charges ζ/ζ := by
  rw [phaseSlopeInfinity,dslope_of_ne _ hζ,slope_def_field]
  simp only [phaseInfinity_zero,sub_zero]

 theorem physicalPhase_tendsto_zero (L : AnalyticLeg) (ξ J : ℝ) (charges : List (ℝ × ℝ))
    {η : ℝ} (hη : 0<η) {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l,0≤(z i).im) :
    Tendsto (fun i=>physicalTheta L ξ η J (Trace.phase ξ η charges) (z i)-(Real.pi:ℂ)*I) l (𝓝 0) := by
  have hc := infinityCoordinate_tendsto L ξ J hη hz hup
  have hh := (phaseInfinity_analyticAt ξ η charges).continuousAt.tendsto.comp hc
  simp only [phaseInfinity_zero] at hh
  apply hh.congr'
  filter_upwards [hc.eventually (phaseInfinity_eq_eventually ξ η charges hη),
    infinityCoordinate_ne_eventually L ξ J hη hz hup] with i he hi
  simpa only [physicalTheta,infinityCoordinate,deck_deck,Function.comp_apply] using he hi

 theorem scaled_physicalPhase_tendsto_zero (L : AnalyticLeg) (ξ J : ℝ) (charges : List (ℝ × ℝ))
    {η : ℝ} (hη : 0<η) (hR : Primitive.radicalMoment ξ η charges=0)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l,0≤(z i).im) :
    Tendsto (fun i=>z i*(physicalTheta L ξ η J (Trace.phase ξ η charges) (z i)-(Real.pi:ℂ)*I)) l (𝓝 0) := by
  have hc := infinityCoordinate_tendsto L ξ J hη hz hup
  have hs := (phaseSlopeInfinity_analyticAt ξ η charges).continuousAt.tendsto.comp hc
  rw [phaseSlopeInfinity_zero ξ η charges hη hR] at hs
  have hh := (scaled_infinityCoordinate_tendsto L ξ J hη hz hup).mul hs
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [hc.eventually (phaseInfinity_eq_eventually ξ η charges hη),
    infinityCoordinate_ne_eventually L ξ J hη hz hup] with i he hi
  dsimp only [Function.comp_apply]
  rw [phaseSlopeInfinity_eq ξ η charges hi,he hi]
  simp only [infinityCoordinate,deck_deck,physicalTheta]
  field_simp [show deck (sheet L ξ η J (z i))≠0 from hi]

#print axioms physicalPhase_tendsto_zero
#print axioms scaled_physicalPhase_tendsto_zero
end CatalanCore.Uniform.Decay.Machine.LownerSheet


