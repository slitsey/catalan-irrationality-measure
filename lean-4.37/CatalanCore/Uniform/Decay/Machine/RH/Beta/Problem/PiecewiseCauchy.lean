module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.IntervalEndpoint
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.GlobalJump

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set

theorem intervalCauchy_eq_of_real_match {f₀ : ℝ → ℂ} {f : ℂ → ℂ} {a b : ℝ}
    (hle : a ≤ b) (hmatch : ∀ t ∈ Ioo a b, f₀ t = f (t : ℂ)) (z : ℂ) :
    (∫ t in a..b, f₀ t * ((t : ℂ) - z)⁻¹) = intervalCauchy f a b z := by
  unfold intervalCauchy
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [hmatch t ht]

theorem cauchy_piecewise_decomposition {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀)
    {f₁ f₂ : ℂ → ℂ} {a x b : ℝ} (ha : a < x) (hb : x < b)
    (h₁ : ∀ t ∈ Ioo a x, f₀ t = f₁ (t : ℂ))
    (h₂ : ∀ t ∈ Ioo x b, f₀ t = f₂ (t : ℂ)) {z : ℂ} (hz : z.im ≠ 0) :
    cauchy f₀ z = intervalCauchy f₁ a x z + intervalCauchy f₂ x b z +
      cauchyAlong (volume.restrict (Icc a b)ᶜ) (fun t : ℝ => (t : ℂ)) f₀ z := by
  have hi := integrable_cauchy hf₀ hz
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable : IntervalIntegrable (fun t : ℝ => f₀ t * ((t : ℂ) - z)⁻¹) volume a x)
    (hi.intervalIntegrable : IntervalIntegrable (fun t : ℝ => f₀ t * ((t : ℂ) - z)⁻¹) volume x b)
  have hwhole : (∫ t in Icc a b, f₀ t * ((t : ℂ) - z)⁻¹) =
      intervalCauchy f₁ a x z + intervalCauchy f₂ x b z := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (ha.trans hb).le,
      ← hsplit, intervalCauchy_eq_of_real_match ha.le h₁,
      intervalCauchy_eq_of_real_match hb.le h₂]
  unfold cauchy cauchyAlong
  rw [← hwhole]
  exact (integral_add_compl measurableSet_Icc hi).symm

theorem tendsto_mul_cauchy_piecewise {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀)
    {f₁ f₂ : ℂ → ℂ} {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hf₁ : AnalyticOnNhd ℂ f₁ U₁) (hf₂ : AnalyticOnNhd ℂ f₂ U₂)
    {L₁ L₂ : NNReal} (hL₁ : LipschitzOnWith L₁ f₁ U₁) (hL₂ : LipschitzOnWith L₂ f₂ U₂)
    {a x b : ℝ} (ha : a < x) (hb : x < b)
    (hab₁ : ∀ t ∈ Icc a x, (t : ℂ) ∈ U₁) (hab₂ : ∀ t ∈ Icc x b, (t : ℂ) ∈ U₂)
    (h₁ : ∀ t ∈ Ioo a x, f₀ t = f₁ (t : ℂ))
    (h₂ : ∀ t ∈ Ioo x b, f₀ t = f₂ (t : ℂ)) :
    Tendsto (fun z => (z - (x : ℂ)) * cauchy f₀ z)
      (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht₁ := tendsto_mul_intervalCauchy hU₁ hf₁ hL₁ ha.le hab₁ (hab₁ x ⟨ha.le, le_rfl⟩)
  have ht₂ := tendsto_mul_intervalCauchy hU₂ hf₂ hL₂ hb.le hab₂ (hab₂ x ⟨le_rfl, hb.le⟩)
  have hzero : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝 (x : ℂ)) (𝓝 0) := by
    simpa only [sub_self, id_eq] using (tendsto_id.sub tendsto_const_nhds :
      Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - x)))
  have htR := (hzero.mul (analyticAt_cauchy_compl_interval hf₀ ha hb).continuousAt.tendsto).mono_left
    (inf_le_left : 𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ 𝓝 (x : ℂ))
  have ht := (ht₁.add ht₂).add htR
  simp only [zero_add, zero_mul] at ht
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  rw [cauchy_piecewise_decomposition hf₀ ha hb h₁ h₂ hz]
  ring

#print axioms tendsto_mul_cauchy_piecewise

end CatalanCore.Uniform.Decay.Machine.RH.Beta
