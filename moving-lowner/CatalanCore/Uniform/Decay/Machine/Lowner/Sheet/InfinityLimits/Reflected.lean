module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.InfinityLimits.Forms
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ReflectedField
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialContinuous
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Bornology
open CatalanCore.Uniform.Decay.Machine.Lowner
open scoped ComplexConjugate

 theorem foldUpper_eq_conj {z : ℂ} (hz : z.im<0) : foldUpper z=conj z := by
  apply Complex.ext <;> simp [foldUpper,abs_of_neg hz]

 theorem norm_foldUpper (z : ℂ) : ‖foldUpper z‖=‖z‖ := by
  by_cases hi : 0≤z.im
  · rw [foldUpper_eq hi]
  · rw [foldUpper_eq_conj (lt_of_not_ge hi),Complex.norm_conj]

 theorem foldUpper_tendsto_cocompact : Tendsto foldUpper (cocompact ℂ) (cocompact ℂ) := by
  have h : Tendsto foldUpper (cocompact ℂ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa only [norm_foldUpper] using (tendsto_norm_cocompact_atTop : Tendsto norm (cocompact ℂ) atTop)
  simpa only [Metric.cobounded_eq_cocompact] using h

 theorem norm_reflectedField (P : ℂ → ℂ) (z : ℂ) :
    ‖reflectedField P z‖=‖P (foldUpper z)-(Real.pi:ℂ)*I‖ := by
  by_cases hi : 0≤z.im
  · rw [reflectedField_upper P hi,foldUpper_eq hi]
  · have hz : z.im<0 := lt_of_not_ge hi
    rw [reflectedField_lower P hz,foldUpper_eq_conj hz]
    have he : conjugateFunction P z+(Real.pi:ℂ)*I=conj (P (conj z)-(Real.pi:ℂ)*I) := by
      simp only [conjugateFunction,Function.comp_apply,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
      ring
    rw [he,Complex.norm_conj]

 theorem norm_scaled_reflectedField (P : ℂ → ℂ) (z : ℂ) :
    ‖z*reflectedField P z‖=‖foldUpper z*(P (foldUpper z)-(Real.pi:ℂ)*I)‖ := by
  rw [norm_mul,norm_reflectedField,norm_mul,norm_foldUpper]

 theorem reflected_physicalField_tendsto_zero (L : AnalyticLeg) (ξ J : ℝ) (charges : List (ℝ × ℝ))
    {η : ℝ} (hη : 0<η) :
    Tendsto (reflectedField (physicalTheta L ξ η J (Trace.phase ξ η charges))) (cocompact ℂ) (𝓝 0) := by
  have hg := physicalPhase_tendsto_zero L ξ J charges hη foldUpper_tendsto_cocompact
    (Eventually.of_forall (fun z : ℂ=>show 0≤(foldUpper z).im from abs_nonneg z.im))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hn := hg.norm
  simp only [norm_zero] at hn
  apply hn.congr'
  exact Eventually.of_forall fun z=>(norm_reflectedField _ z).symm

 theorem scaled_reflected_physicalField_tendsto_zero (L : AnalyticLeg) (ξ J : ℝ) (charges : List (ℝ × ℝ))
    {η : ℝ} (hη : 0<η) (hR : Primitive.radicalMoment ξ η charges=0) :
    Tendsto (fun z=>z*reflectedField (physicalTheta L ξ η J (Trace.phase ξ η charges)) z)
      (cocompact ℂ) (𝓝 0) := by
  have hg := scaled_physicalPhase_tendsto_zero L ξ J charges hη hR foldUpper_tendsto_cocompact
    (Eventually.of_forall (fun z : ℂ=>show 0≤(foldUpper z).im from abs_nonneg z.im))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hn := hg.norm
  simp only [norm_zero] at hn
  apply hn.congr'
  exact Eventually.of_forall fun z=>(norm_scaled_reflectedField _ z).symm

#print axioms reflected_physicalField_tendsto_zero
#print axioms scaled_reflected_physicalField_tendsto_zero
end CatalanCore.Uniform.Decay.Machine.LownerSheet

