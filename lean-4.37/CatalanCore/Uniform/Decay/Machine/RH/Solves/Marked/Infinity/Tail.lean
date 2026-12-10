module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.UniformCauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyInversion
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BoundedProduct

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric MeasureTheory Bornology

noncomputable def tailPrimitive (f : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  -z⁻¹ * (∫ s in (0 : ℝ)..T, f (s : ℂ)) - z⁻¹ ^ 2 * Beta.intervalCauchy f 0 T z⁻¹

theorem tailPrimitive_uniform_bound {T : ℝ} (hT : 0 < T) :
    ∃ A > (0 : ℝ), ∀ {U : Set ℂ}, IsOpen U → (0 : ℂ) ∈ U →
      (∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U) →
      ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f U → f 0 = 0 →
      ∀ {L : NNReal}, LipschitzOnWith L f U →
      ∀ z : ℂ, z⁻¹ ∈ U → ‖z⁻¹‖ ≤ T / 2 → z.im ≠ 0 → ‖tailPrimitive f T z‖ ≤ A * L := by
  obtain ⟨B, hB, hbound⟩ := uniform_zero_intervalCauchy hT
  refine ⟨(T / 2) * T ^ 2 + (T / 2) ^ 2 * B, by positivity, ?_⟩
  intro U hU h0 hsource f hf hf0 L hL z hz hzN him
  have hM : ‖∫ s in (0 : ℝ)..T, f (s : ℂ)‖ ≤ (L : ℝ) * T ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    have hh : ∀ s ∈ Icc (0 : ℝ) T, ‖f (s : ℂ)‖ ≤ (L : ℝ) * T := by
      intro s hs
      have hb := hL.dist_le_mul (s : ℂ) (hsource s hs) 0 h0
      rw [hf0, dist_zero_right, dist_zero_right] at hb
      have hsn : ‖(s : ℂ)‖ ≤ T := by
        simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
      exact hb.trans (mul_le_mul_of_nonneg_left hsn L.coe_nonneg)
    have hb : ‖∫ s in Icc (0 : ℝ) T, f (s : ℂ)‖ ≤ (L : ℝ) * T * volume.real (Icc (0 : ℝ) T) :=
      norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hh
    simpa only [Measure.real, Real.volume_Icc, sub_zero, max_eq_left hT.le,
      ENNReal.toReal_ofReal hT.le, pow_two, mul_assoc] using hb
  have hC := hbound hU h0 hsource hf hf0 hL z⁻¹ hz hzN (Beta.inv_im_ne_zero him)
  unfold tailPrimitive
  calc
    _ ≤ ‖-z⁻¹ * (∫ s in (0 : ℝ)..T, f (s : ℂ))‖ + ‖z⁻¹ ^ 2 * Beta.intervalCauchy f 0 T z⁻¹‖ := norm_sub_le _ _
    _ = ‖z⁻¹‖ * ‖∫ s in (0 : ℝ)..T, f (s : ℂ)‖ + ‖z⁻¹‖ ^ 2 * ‖Beta.intervalCauchy f 0 T z⁻¹‖ := by
      rw [norm_mul, norm_neg, norm_mul, norm_pow]
    _ ≤ (T / 2) * ((L : ℝ) * T ^ 2) + (T / 2) ^ 2 * (B * L) := by gcongr
    _ = _ := by ring

theorem tailPrimitive_limit {T : ℝ} (hT : 0 < T) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hf0 : f 0 = 0)
    {L : NNReal} (hL : LipschitzOnWith L f U) :
    Tendsto (tailPrimitive f T) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  let F : Filter ℂ := cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}
  have hi : Tendsto (fun z : ℂ => z⁻¹) F (𝓝 0) := tendsto_inv₀_cobounded.mono_left inf_le_left
  obtain ⟨B, hB, hbound⟩ := uniform_zero_intervalCauchy hT
  have hb : ∀ᶠ z : ℂ in F, ‖Beta.intervalCauchy f 0 T z⁻¹‖ ≤ B * L := by
    have him : ∀ᶠ z : ℂ in F, z.im ≠ 0 := by
      simp only [F, eventually_inf_principal]
      exact Eventually.of_forall (fun z hz => hz)
    have hsmall : ∀ᶠ z : ℂ in F, ‖z⁻¹‖ < T / 2 :=
      hi.norm.eventually (Iio_mem_nhds (by simpa only [norm_zero] using half_pos hT))
    filter_upwards [him, hi.eventually (hU.mem_nhds h0), hsmall] with z hz hzU hzN
    exact hbound hU h0 hsource hf hf0 hL z⁻¹ hzU hzN.le (Beta.inv_im_ne_zero hz)
  have hi2 : Tendsto (fun z : ℂ => z⁻¹ ^ 2) F (𝓝 0) := by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hi.pow 2
  have hprod := Beta.tendsto_mul_zero_of_norm_bound hi2 hb
  have hfirst := hi.mul_const (∫ s in (0 : ℝ)..T, f (s : ℂ))
  simp only [zero_mul] at hfirst
  have ht := hfirst.neg.sub hprod
  simp only [neg_zero, sub_zero] at ht
  change Tendsto (fun z : ℂ => -z⁻¹ * (∫ s in (0 : ℝ)..T, f (s : ℂ)) -
    z⁻¹ ^ 2 * Beta.intervalCauchy f 0 T z⁻¹) F (𝓝 0)
  simpa only [Pi.neg_apply, Pi.sub_apply, neg_mul] using ht

#print axioms tailPrimitive_limit
#print axioms tailPrimitive_uniform_bound

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
