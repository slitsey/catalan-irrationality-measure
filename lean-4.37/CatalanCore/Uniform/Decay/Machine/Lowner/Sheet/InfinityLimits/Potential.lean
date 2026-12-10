module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.InfinityLimits.Reflected
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialUpper
public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Continuation
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Bornology
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

 theorem vertical_tendsto_cocompact (x : ℝ) :
    Tendsto (LownerField.vertical x) atTop (cocompact ℂ) := by
  have hn : Tendsto (fun y=>‖LownerField.vertical x y‖) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with y hy
    exact hy.trans (by simpa only [LownerField.vertical_im] using Complex.im_le_norm (LownerField.vertical x y))
  have hh := tendsto_norm_atTop_iff_cobounded.mp hn
  simpa only [Metric.cobounded_eq_cocompact] using hh

 theorem reflectedPotential_vertical_limit (L : AnalyticLeg) (ξ J : ℝ) (charges : List (ℝ × ℝ))
    {η : ℝ} (hη : 0<η) (ha : L.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hR : Primitive.radicalMoment ξ η charges=0) (x : ℝ) :
    Tendsto (fun y=>reflectedPotential L ξ η J (Trace.potential ξ η charges)
      (LownerField.vertical x y)-2*Real.pi*y) atTop (𝓝 (-2*Primitive.L ξ η charges)) := by
  classical
  let z := LownerField.vertical x
  have hz : Tendsto z atTop (cocompact ℂ) := vertical_tendsto_cocompact x
  have hup : ∀ᶠ y : ℝ in atTop,0≤(z y).im := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    simpa only [z,LownerField.vertical_im] using hy
  have hc := infinityCoordinate_tendsto L ξ J hη hz hup
  have hr := (primitiveRemainderInfinity_analyticAt ξ η charges).continuousAt.tendsto.comp hc
  rw [primitiveRemainderInfinity_zero ξ η charges hη,hR] at hr
  simp only [Complex.ofReal_zero,sub_zero] at hr
  have hfar : ∀ᶠ y : ℝ in atTop,z y∉L.range := hz.eventually L.isCompact_range.compl_mem_cocompact
  have hpos : ∀ᶠ y : ℝ in atTop,0<(z y).im := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simpa only [z,LownerField.vertical_im] using hy
  have hrem : Tendsto (fun y=>Trace.potential ξ η charges (sheet L ξ η J (z y))-(Real.pi:ℂ)*I*z y)
      atTop (𝓝 (Trace.constant ξ η charges)) := by
    apply hr.congr'
    filter_upwards [hfar,hpos] with y hy hi
    have hcoord : infinityCoordinate L ξ η J (z y)∈upper :=
      deck_mem_upper (sheet_upper L hη ha hJ hy hi)
    have he := primitiveRemainderInfinity_eq ξ η charges hη hcoord
    dsimp only [Function.comp_apply]
    rw [he]
    simp only [infinityCoordinate,deck_deck]
    rw [sheet_projection L hη.ne' ha hJ hy]
  have he := Complex.continuous_re.continuousAt.tendsto.comp (hrem.const_mul (-2:ℂ))
  have hconst : ((-2:ℂ)*Trace.constant ξ η charges).re=-2*Primitive.L ξ η charges := by
    simp [Trace.constant]
  rw [hconst] at he
  apply he.congr'
  filter_upwards [hfar,hpos] with y hy hi
  dsimp only [Function.comp_apply]
  rw [reflectedPotential_eq_upper L ξ η J _ hi.le]
  simp only [upperPotential,if_neg hy,physicalPrimitive]
  simp [Complex.mul_re,Complex.sub_re,z,LownerField.vertical]
  <;> ring

#print axioms reflectedPotential_vertical_limit
end CatalanCore.Uniform.Decay.Machine.LownerSheet

