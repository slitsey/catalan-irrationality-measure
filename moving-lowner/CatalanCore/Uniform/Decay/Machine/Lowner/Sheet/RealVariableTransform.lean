module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealVariableMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealParameter

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal

 theorem realDensity_intervalIntegrable {f : ℝ → ℝ≥0} (hf : Measurable f) {a b : ℝ}
    (hab : a ≤ b) [IsFiniteMeasure (realDensityMeasure f a b)] {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Icc a b) :
    IntervalIntegrable (fun x => (f x : ℝ) • (z-(x : ℂ))⁻¹) volume a b := by
  have hK : IsClosed (Complex.ofReal '' Icc a b) := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hk := cauchy_kernel_integrable hK (realDensityMeasure_carrier f a b) hz
  have hmap : Integrable (fun x : ℝ => (z-(x : ℂ))⁻¹)
      ((volume.restrict (Ioc a b)).withDensity (fun x => (f x : ℝ≥0∞))) :=
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hk
  have hi := (integrable_withDensity_iff_integrable_smul hf).mp hmap
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  change Integrable (fun x => (f x : ℝ) • (z-(x : ℂ))⁻¹) (volume.restrict (Ioc a b))
  simpa only [NNReal.smul_def] using hi

/-- The same substitution works for every real density, including the analytic
quarter-germ pullback on a band; the parameter speed vanishes at both ends. -/
theorem realSmooth_leg_transform (a b : ℝ) (hab : a < b) (H : ℂ → ℂ) (z : ℂ) :
    legTransform (realSmoothLeg a b hab)
      (fun τ => deriv (realSmoothLeg a b hab).γ τ*H ((realSmoothLeg a b hab).γ τ)) z =
      ∫ x in a..b, H (x : ℂ)/(z-(x : ℂ)) := by
  let φ : ℝ → ℝ := fun t => a+(b-a)*(3*t^2-2*t^3)
  have hc : ContinuousOn φ (uIcc (0 : ℝ) 1) := by dsimp [φ]; fun_prop
  have hd (t : ℝ) : HasDerivAt φ ((b-a)*(6*t-6*t^2)) t := by
    have hh := (((((hasDerivAt_id t).pow 2).const_mul 3).sub
      (((hasDerivAt_id t).pow 3).const_mul 2)).const_mul (b-a)).const_add a
    convert! hh using 1 <;> dsimp [φ] <;> ring
  have hn : ∀ t ∈ uIcc (0 : ℝ) 1, 0 ≤ (b-a)*(6*t-6*t^2) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact mul_nonneg (sub_nonneg.mpr hab.le) (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have he := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun x : ℝ => H (x : ℂ)/(z-(x : ℂ))) hc (fun t _ => hd t) (fun t ht => hn t (Ioo_subset_Icc_self ht))
  have h0 : φ 0 = a := by dsimp [φ]; ring
  have h1 : φ 1 = b := by dsimp [φ]; ring
  rw [h0,h1] at he
  rw [←he]
  unfold legTransform kern
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only [Function.comp_def]
  rw [realSmoothLeg_deriv_real]
  change (((b-a)*(6*t-6*t^2) : ℝ) : ℂ)*H (realParameter a b (t : ℂ))/(z-realParameter a b (t : ℂ)) = _
  rw [realParameter_ofReal]
  simp only [Complex.real_smul]
  dsimp only [φ]
  ring

 theorem realSmooth_signed_cauchy (a b : ℝ) (hab : a < b) {f g : ℝ → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (realDensityMeasure f a b)] [IsFiniteMeasure (realDensityMeasure g a b)]
    (H : ℂ → ℂ) (hH : ∀ x ∈ Icc a b, H (x : ℂ) = (((f x : ℝ)-(g x : ℝ) : ℝ) : ℂ))
    {z : ℂ} (hz : z ∉ Complex.ofReal '' Icc a b) :
    legTransform (realSmoothLeg a b hab)
      (fun τ => deriv (realSmoothLeg a b hab).γ τ*H ((realSmoothLeg a b hab).γ τ)) z =
      cauchyTransform (realDensityMeasure f a b) z-cauchyTransform (realDensityMeasure g a b) z := by
  rw [realSmooth_leg_transform,realDensityMeasure_cauchy hf hab.le,realDensityMeasure_cauchy hg hab.le,
    ←intervalIntegral.integral_sub (realDensity_intervalIntegrable hf hab.le hz) (realDensity_intervalIntegrable hg hab.le hz)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab.le] at hx
  dsimp only
  rw [hH x hx]
  simp only [Complex.real_smul,ofReal_sub]
  ring

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realSmooth_signed_cauchy
