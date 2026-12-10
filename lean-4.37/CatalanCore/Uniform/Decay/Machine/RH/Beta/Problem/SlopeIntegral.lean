module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Holomorphy

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

theorem dslope_symm (f : ℂ → ℂ) (a b : ℂ) : dslope f a b = dslope f b a := by
  by_cases h : b = a
  · subst b; rfl
  · rw [dslope_of_ne f h, dslope_of_ne f (Ne.symm h), slope_comm]

theorem norm_dslope_le_of_lipschitzOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {L : NNReal} (hL : LipschitzOnWith L f U)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) : ‖dslope f a b‖ ≤ L := by
  by_cases h : b = a
  · subst b
    rw [dslope_same]
    exact (hf a ha).differentiableAt.hasDerivAt.le_of_lipschitzOn (hU.mem_nhds ha) hL
  · rw [dslope_of_ne f h, slope_def_field, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mpr
    simpa only [dist_eq_norm] using hL.dist_le_mul b hb a ha

/-- The regular remainder after subtracting an analytic density at the pole is
holomorphic through the integration segment. -/
theorem differentiableOn_integral_dslope {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {L : NNReal} (hL : LipschitzOnWith L f U)
    {a b : ℝ} (hab : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) :
    DifferentiableOn ℂ (fun w => ∫ t in Icc a b, dslope f (t : ℂ) w) U := by
  have hmeas : ∀ w ∈ U, AEStronglyMeasurable (fun t : ℝ => dslope f (t : ℂ) w)
      (volume.restrict (Icc a b)) := by
    intro w hw
    have hc : ContinuousOn (dslope f w) U :=
      fun v hv => ((hf v hv).dslope w).continuousAt.continuousWithinAt
    have ht : ContinuousOn (fun t : ℝ => dslope f w (t : ℂ)) (Icc a b) :=
      hc.comp Complex.continuous_ofReal.continuousOn hab
    have hm : AEStronglyMeasurable (fun t : ℝ => dslope f w (t : ℂ))
        (volume.restrict (Icc a b)) := ht.aestronglyMeasurable (μ := volume) measurableSet_Icc
    convert hm using 1
    funext t
    exact dslope_symm f (t : ℂ) w
  have hbound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc a b)), ∀ w ∈ U,
      ‖dslope f (t : ℂ) w‖ ≤ (L : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro w hw
    exact norm_dslope_le_of_lipschitzOn hU hf hL (hab t ht) hw
  have hdiff : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc a b)),
      DifferentiableOn ℂ (fun w => dslope f (t : ℂ) w) U := by
    filter_upwards [] with t
    intro w hw
    exact ((hf w hw).dslope (t : ℂ)).differentiableAt.differentiableWithinAt
  intro w hw
  exact (hasDerivAt_integral_of_dominated_of_differentiableOn hU hw hmeas hbound
    (integrable_const (L : ℝ)) hdiff).differentiableAt.differentiableWithinAt

#print axioms differentiableOn_integral_dslope

end CatalanCore.Uniform.Decay.Machine.RH.Beta
