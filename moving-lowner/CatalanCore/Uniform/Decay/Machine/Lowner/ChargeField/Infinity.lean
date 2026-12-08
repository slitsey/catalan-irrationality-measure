module

public import CatalanCore.Uniform.Decay.Machine.CauchyRepPotential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerField
open MeasureTheory Set Filter Topology

private theorem centered_kernel_bound {R : ℝ} (hR : 0 ≤ R) {z s : ℂ}
    (hz : max (2 * R) 1 ≤ ‖z‖) (hs : ‖s‖ ≤ R) :
    |Real.log ‖1 - s / z‖| ≤ |Real.log (1 / 2 : ℝ)| + |Real.log (3 / 2 : ℝ)| := by
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hzR : 2 * R ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hn : ‖s / z‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_div]
    apply (div_le_iff₀ (by positivity : 0 < ‖z‖)).mpr
    linarith
  have hlow : (1 / 2 : ℝ) ≤ ‖1 - s / z‖ := by
    have he := norm_sub_norm_le (1 : ℂ) (s / z)
    simp only [norm_one] at he
    linarith
  have hupp : ‖1 - s / z‖ ≤ (3 / 2 : ℝ) := by
    have he := norm_sub_le (1 : ℂ) (s / z)
    simp only [norm_one] at he
    linarith
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hlow
  have hu := Real.log_le_log (by linarith : 0 < ‖1 - s / z‖) hupp
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Real.log (3 / 2 : ℝ)), neg_abs_le (Real.log (1 / 2 : ℝ)),
    abs_nonneg (Real.log (3 / 2 : ℝ)), abs_nonneg (Real.log (1 / 2 : ℝ))]

/-- The logarithmic potential minus its total mass times log |z| tends to zero for compactly carried finite measures. -/
theorem centered_logPotential_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) (z : ι → ℂ)
    (hz : Tendsto (fun i => ‖z i‖) l atTop) :
    Tendsto (fun i => logPotential μ (z i) - μ.real univ * Real.log ‖z i‖) l (𝓝 0) := by
  let F : ι → ℂ → ℝ := fun i s => Real.log ‖1 - s / z i‖
  let B : ℝ := |Real.log (1 / 2 : ℝ)| + |Real.log (3 / 2 : ℝ)|
  have hmeas (i : ι) : AEStronglyMeasurable (F i) μ := by
    exact (by fun_prop : Measurable (fun s : ℂ => Real.log ‖1 - s / z i‖)).aestronglyMeasurable
  have hev : ∀ᶠ i in l, max (2 * R) 1 ≤ ‖z i‖ := hz.eventually (eventually_ge_atTop _)
  have hbound : ∀ᶠ i in l, ∀ᵐ s ∂μ, ‖F i s‖ ≤ B := by
    filter_upwards [hev] with i hi
    filter_upwards [hμ] with s hs
    exact centered_kernel_bound hR hi hs
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun i => F i s) l (𝓝 0) := by
    exact Eventually.of_forall fun s => by
      have hn : Tendsto (fun i => ‖s / z i‖) l (𝓝 0) := by
        simpa only [norm_div] using (tendsto_const_nhds.div_atTop hz)
      have hs : Tendsto (fun i => s / z i) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hn
      have hu : Tendsto (fun i => 1 - s / z i) l (𝓝 (1 : ℂ)) := by simpa using tendsto_const_nhds.sub hs
      have hl := (Real.continuousAt_log (by norm_num : ‖(1 : ℂ)‖ ≠ 0)).tendsto.comp hu.norm
      simpa only [F, Function.comp_def, norm_one, Real.log_one] using hl
  have hint : Tendsto (fun i => ∫ s, F i s ∂μ) l (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (f := fun _ : ℂ => (0 : ℝ)) (fun _ => B)
      (Eventually.of_forall hmeas) hbound (integrable_const B) hlim
  apply hint.congr'
  filter_upwards [hev, hbound] with i hi hib
  have hz1 : 1 ≤ ‖z i‖ := (le_max_right _ _).trans hi
  have hzR : 2 * R ≤ ‖z i‖ := (le_max_left _ _).trans hi
  have hz0 : z i ≠ 0 := norm_ne_zero_iff.mp (by positivity : ‖z i‖ ≠ 0)
  have hfi : Integrable (F i) μ := Integrable.of_bound (hmeas i) B hib
  have hae : (fun s => Real.log ‖z i - s‖) =ᵐ[μ] (fun s => F i s + Real.log ‖z i‖) := by
    filter_upwards [hμ] with s hs
    have hzs : z i - s ≠ 0 := by
      intro he
      have he' : z i = s := sub_eq_zero.mp he
      rw [he'] at hz1 hzR
      linarith
    have he : 1 - s / z i = (z i - s) / z i := by field_simp
    dsimp [F]
    rw [he, norm_div, Real.log_div (norm_ne_zero_iff.mpr hzs) (norm_ne_zero_iff.mpr hz0)]
    ring
  unfold logPotential
  rw [integral_congr_ae hae, integral_add hfi (integrable_const _)]
  simp only [integral_const, smul_eq_mul]
  ring

/-- Equal signed masses cancel the logarithmic term at infinity. -/
theorem signed_logPotential_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) (hν : ∀ᵐ s ∂ν, ‖s‖ ≤ R)
    (hm : μ.real univ = ν.real univ) (z : ι → ℂ) (hz : Tendsto (fun i => ‖z i‖) l atTop) :
    Tendsto (fun i => logPotential μ (z i) - logPotential ν (z i)) l (𝓝 0) := by
  have he := (centered_logPotential_tendsto μ hR hμ z hz).sub
    (centered_logPotential_tendsto ν hR hν z hz)
  simpa only [hm, sub_sub_sub_cancel_right, sub_self] using he

end CatalanCore.Uniform.Decay.Machine.LownerField
#print axioms CatalanCore.Uniform.Decay.Machine.LownerField.signed_logPotential_tendsto
