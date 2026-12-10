module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Cauchy

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set Metric

noncomputable def cauchyAlong {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ψ f : α → ℂ) (z : ℂ) : ℂ := ∫ a, f a * (ψ a - z)⁻¹ ∂μ

theorem integrable_cauchyAlong {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hd : ∀ᵐ a ∂μ, δ ≤ ‖ψ a - z‖) :
    Integrable (fun a => f a * (ψ a - z)⁻¹) μ := by
  apply (hf.norm.mul_const δ⁻¹).mono'
    (hf.aestronglyMeasurable.mul (hψ.sub aestronglyMeasurable_const).inv₀)
  filter_upwards [hd] with a ha
  change ‖f a * (ψ a - z)⁻¹‖ ≤ ‖f a‖ * δ⁻¹
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ ha) (norm_nonneg _)

/-- A Cauchy integral is holomorphic across points separated from the source,
including real points off the source interval. -/
theorem hasDerivAt_cauchyAlong {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hd : ∀ᵐ a ∂μ, δ ≤ ‖ψ a - z‖) :
    HasDerivAt (cauchyAlong μ ψ f) (∫ a, f a * ((ψ a - z)⁻¹) ^ 2 ∂μ) z := by
  have hs : ball z (δ / 2) ∈ 𝓝 z := ball_mem_nhds z (by positivity)
  have hsep : ∀ᵐ a ∂μ, ∀ w ∈ ball z (δ / 2), δ / 2 ≤ ‖ψ a - w‖ := by
    filter_upwards [hd] with a ha
    intro w hw
    have hb : ‖w - z‖ < δ / 2 := mem_ball_iff_norm.mp hw
    have ht : ‖ψ a - z‖ ≤ ‖ψ a - w‖ + ‖w - z‖ := by
      calc
        ‖ψ a - z‖ = ‖(ψ a - w) + (w - z)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  have hne : ∀ᵐ a ∂μ, ∀ w ∈ ball z (δ / 2), ψ a - w ≠ 0 := by
    filter_upwards [hsep] with a ha
    intro w hw
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (ha w hw))
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun a => f a * (ψ a - w)⁻¹) μ :=
    hf.aestronglyMeasurable.mul (hψ.sub aestronglyMeasurable_const).inv₀
  have hm' : AEStronglyMeasurable (fun a => f a * ((ψ a - z)⁻¹) ^ 2) μ :=
    hf.aestronglyMeasurable.mul ((hψ.sub aestronglyMeasurable_const).inv₀.pow 2)
  have hbound : ∀ᵐ a ∂μ, ∀ w ∈ ball z (δ / 2),
      ‖f a * ((ψ a - w)⁻¹) ^ 2‖ ≤ ‖f a‖ * (δ / 2)⁻¹ ^ 2 := by
    filter_upwards [hsep] with a ha
    intro w hw
    rw [norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [norm_inv]
    exact inv_anti₀ (by positivity) (ha w hw)
  have hder : ∀ᵐ a ∂μ, ∀ w ∈ ball z (δ / 2),
      HasDerivAt (fun v : ℂ => f a * (ψ a - v)⁻¹)
        (f a * ((ψ a - w)⁻¹) ^ 2) w := by
    filter_upwards [hne] with a ha
    intro w hw
    simpa only [Pi.sub_apply, Pi.inv_apply, id_eq, sub_zero, zero_sub, neg_neg,
      mul_one, one_mul, div_eq_mul_inv, inv_pow] using
      (((hasDerivAt_const w (ψ a)).sub (hasDerivAt_id w)).inv (ha w hw)).const_mul (f a)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall hmeas) (integrable_cauchyAlong hψ hf hδ hd) hm'
    hbound (hf.norm.mul_const _) hder).2

#print axioms hasDerivAt_cauchyAlong

theorem analyticAt_cauchyAlong {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hd : ∀ᵐ a ∂μ, δ ≤ ‖ψ a - z‖) :
    AnalyticAt ℂ (cauchyAlong μ ψ f) z := by
  have hh : DifferentiableOn ℂ (cauchyAlong μ ψ f) (ball z (δ / 2)) := by
    intro w hw
    have hdw : ∀ᵐ a ∂μ, δ / 2 ≤ ‖ψ a - w‖ := by
      filter_upwards [hd] with a ha
      have hb : ‖w - z‖ < δ / 2 := mem_ball_iff_norm.mp hw
      have ht : ‖ψ a - z‖ ≤ ‖ψ a - w‖ + ‖w - z‖ := by
        calc
          ‖ψ a - z‖ = ‖(ψ a - w) + (w - z)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      linarith
    exact (hasDerivAt_cauchyAlong hψ hf (by positivity) hdw).differentiableAt.differentiableWithinAt
  exact hh.analyticAt (ball_mem_nhds z (by positivity))

end CatalanCore.Uniform.Decay.Machine.RH.Beta
