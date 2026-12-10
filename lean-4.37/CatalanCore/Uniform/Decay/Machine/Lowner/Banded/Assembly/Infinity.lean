module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.InfinityLimits.Potential
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open Set Filter Topology Complex
open LownerSheet CoverAux


/-- Escape removes the junction and arc, and the physical reciprocal coordinate
stays on the closed upper bank, including real base points. -/
theorem infinityCoordinate_nonnegative_eventually (leg : AnalyticLeg) (ξ J : ℝ)
    {η : ℝ} (hη : 0<η) (ha : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : leg.γ 1=(J:ℂ))
    (hleg : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    {α : Type*} {l : Filter α} {z : α → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hu : ∀ᶠ i in l,0≤(z i).im) :
    ∀ᶠ i in l,0≤(infinityCoordinate leg ξ η J (z i)).im := by
  filter_upwards [hz.eventually leg.isCompact_range.compl_mem_cocompact,hu] with i hi hui
  by_cases hp : 0<(z i).im
  · exact (deck_mem_upper (sheet_upper leg hη ha hJ hi hp)).le
  · have him : (z i).im=0 := le_antisymm (le_of_not_gt hp) hui
    have hre : ((z i).re:ℂ)=z i := by apply Complex.ext <;> simp [him]
    have hne : (z i).re≠J := by
      intro he
      apply hi
      refine ⟨1,by norm_num,?_⟩
      simpa only [Complex.ofReal_one,hJ,he] using hre
    rcases lt_or_gt_of_ne hne with hl|hr
    · rw [infinityCoordinate,←hre,sheet_real_left leg hη ha hJ hleg hl,deck_deck,
        (rawRealSheet_positive hη (z i).re).2]
    · rw [infinityCoordinate,←hre,sheet_real_right leg hη ha hJ hleg hr]
      simp only [deck,neg_im,inv_im,(rawRealSheet_positive hη (z i).re).2,neg_zero,zero_div,le_refl]

/-- A germ identity on the closed upper punctured neighbourhood transports
limits on the physical bank, including its real boundary. -/
theorem phase_limit_of_germ (leg : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    (ha : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : leg.γ 1=(J:ℂ))
    (hleg : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (Θ f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0=0)
    (he : ∀ᶠ ζ : ℂ in 𝓝 0, 0≤ζ.im → ζ≠0 → f ζ=Θ (deck ζ)-(Real.pi:ℂ)*I)
    {α : Type*} {l : Filter α} {z : α → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hu : ∀ᶠ i in l,0≤(z i).im) :
    Tendsto (fun i => physicalTheta leg ξ η J Θ (z i)-(Real.pi:ℂ)*I) l (𝓝 0) := by
  have hc := infinityCoordinate_tendsto leg ξ J hη hz hu
  have hh := hf.continuousAt.tendsto.comp hc
  rw [hf0] at hh
  apply hh.congr'
  filter_upwards [hc.eventually he,infinityCoordinate_nonnegative_eventually leg ξ J hη ha hJ hleg hz hu,
    infinityCoordinate_ne_eventually leg ξ J hη hz hu] with i hi hclosed hn
  simpa only [physicalTheta,infinityCoordinate,deck_deck,Function.comp_apply] using hi hclosed hn

theorem scaled_phase_limit_of_germ (leg : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    (ha : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : leg.γ 1=(J:ℂ))
    (hleg : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (Θ f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0=0) (hfd : deriv f 0=0)
    (he : ∀ᶠ ζ : ℂ in 𝓝 0, 0≤ζ.im → ζ≠0 → f ζ=Θ (deck ζ)-(Real.pi:ℂ)*I)
    {α : Type*} {l : Filter α} {z : α → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hu : ∀ᶠ i in l,0≤(z i).im) :
    Tendsto (fun i => z i*(physicalTheta leg ξ η J Θ (z i)-(Real.pi:ℂ)*I)) l (𝓝 0) := by
  have hc := infinityCoordinate_tendsto leg ξ J hη hz hu
  have hs := (hf.dslope 0).continuousAt.tendsto.comp hc
  simp only [dslope_same,hfd] at hs
  have hh := (scaled_infinityCoordinate_tendsto leg ξ J hη hz hu).mul hs
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [hc.eventually he,infinityCoordinate_nonnegative_eventually leg ξ J hη ha hJ hleg hz hu,
    infinityCoordinate_ne_eventually leg ξ J hη hz hu] with i hi hclosed hn
  dsimp only [Function.comp_apply]
  rw [dslope_of_ne _ hn,slope_def_field,hf0,sub_zero,hi hclosed hn]
  simp only [infinityCoordinate,deck_deck,physicalTheta]
  field_simp [show deck (sheet leg ξ η J (z i))≠0 from hn]
  <;> ring

theorem reflected_limits_of_germ (leg : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    (ha : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : leg.γ 1=(J:ℂ))
    (hleg : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (Θ f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0=0) (hfd : deriv f 0=0)
    (he : ∀ᶠ ζ : ℂ in 𝓝 0, 0≤ζ.im → ζ≠0 → f ζ=Θ (deck ζ)-(Real.pi:ℂ)*I) :
    Tendsto (reflectedField (physicalTheta leg ξ η J Θ)) (cocompact ℂ) (𝓝 0) ∧
    Tendsto (fun z => z*reflectedField (physicalTheta leg ξ η J Θ) z) (cocompact ℂ) (𝓝 0) := by
  have hu : ∀ᶠ z : ℂ in cocompact ℂ,0≤(foldUpper z).im :=
    Eventually.of_forall (fun z => abs_nonneg z.im)
  constructor
  · have h := phase_limit_of_germ leg ξ J hη ha hJ hleg Θ f hf hf0 he foldUpper_tendsto_cocompact hu
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hn := h.norm
    simp only [norm_zero] at hn
    apply hn.congr'
    exact Eventually.of_forall (fun z => (norm_reflectedField _ z).symm)
  · have h := scaled_phase_limit_of_germ leg ξ J hη ha hJ hleg Θ f hf hf0 hfd he foldUpper_tendsto_cocompact hu
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hn := h.norm
    simp only [norm_zero] at hn
    apply hn.congr'
    exact Eventually.of_forall (fun z => (norm_scaled_reflectedField _ z).symm)

/-- The primitive germ need only agree in the upper half-plane. Vertical
normalization never evaluates it on a boundary bank. -/
theorem potential_limit_of_germ (leg : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    (ha : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : leg.γ 1=(J:ℂ))
    (W r : ℂ → ℂ) (hr : AnalyticAt ℂ r 0) {C : ℂ} (hr0 : r 0=C)
    (he : ∀ᶠ ζ : ℂ in 𝓝 0,ζ ∈ upper → r ζ=W (deck ζ)-(Real.pi:ℂ)*I*projection ξ η (deck ζ))
    (x : ℝ) :
    Tendsto (fun y => reflectedPotential leg ξ η J W (LownerField.vertical x y)-2*Real.pi*y)
      atTop (𝓝 (-2*C.re)) := by
  let z := LownerField.vertical x
  have hz : Tendsto z atTop (cocompact ℂ) := vertical_tendsto_cocompact x
  have hu : ∀ᶠ y : ℝ in atTop,0≤(z y).im := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    simpa only [z,LownerField.vertical_im] using hy
  have hc := infinityCoordinate_tendsto leg ξ J hη hz hu
  have h := hr.continuousAt.tendsto.comp hc
  rw [hr0] at h
  have hfar : ∀ᶠ y : ℝ in atTop,z y ∉ leg.range := hz.eventually leg.isCompact_range.compl_mem_cocompact
  have hpos : ∀ᶠ y : ℝ in atTop,0<(z y).im := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simpa only [z,LownerField.vertical_im] using hy
  have hm : Tendsto (fun y => W (sheet leg ξ η J (z y))-(Real.pi:ℂ)*I*z y) atTop (𝓝 C) := by
    apply h.congr'
    filter_upwards [hc.eventually he,hfar,hpos] with y he hy hi
    have hcoord : infinityCoordinate leg ξ η J (z y) ∈ upper :=
      deck_mem_upper (sheet_upper leg hη ha hJ hy hi)
    dsimp only [Function.comp_apply]
    rw [he hcoord]
    simp only [infinityCoordinate,deck_deck]
    rw [sheet_projection leg hη.ne' ha hJ hy]
  have hh := Complex.continuous_re.continuousAt.tendsto.comp (hm.const_mul (-2:ℂ))
  have hC : ((-2:ℂ)*C).re = -2*C.re := by simp
  rw [hC] at hh
  apply hh.congr'
  filter_upwards [hfar,hpos] with y hy hi
  dsimp only [Function.comp_apply]
  rw [reflectedPotential_eq_upper leg ξ η J _ hi.le]
  simp only [upperPotential,if_neg hy,physicalPrimitive]
  simp [Complex.mul_re,Complex.sub_re,z,LownerField.vertical]
  <;> ring
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.reflected_limits_of_germ
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.potential_limit_of_germ


