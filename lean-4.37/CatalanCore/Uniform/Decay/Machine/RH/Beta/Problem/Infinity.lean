module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Separated

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set Bornology

/-- The compact-source Cauchy estimate, with an arbitrary complex density.
The estimate follows the finite-measure proof in `Machine/CauchyRepCore.lean`. -/
theorem norm_cauchyAlong_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hf : Integrable f μ) {R : ℝ}
    (hR : ∀ᵐ a ∂μ, ‖ψ a‖ ≤ R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) (hz0 : 0 < ‖z‖) :
    ‖cauchyAlong μ ψ f z‖ ≤ (2 / ‖z‖) * ∫ a, ‖f a‖ ∂μ := by
  unfold cauchyAlong
  calc
    ‖∫ a, f a * (ψ a - z)⁻¹ ∂μ‖ ≤ ∫ a, (2 / ‖z‖) * ‖f a‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
      filter_upwards [hR] with a ha
      have hd : ‖z‖ / 2 ≤ ‖ψ a - z‖ := by
        have ht : ‖z‖ ≤ ‖z - ψ a‖ + ‖ψ a‖ := by
          calc
            ‖z‖ = ‖(z - ψ a) + ψ a‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        rw [norm_sub_rev] at ht
        linarith
      rw [norm_mul, norm_inv]
      have hi := inv_anti₀ (by positivity : 0 < ‖z‖ / 2) hd
      rw [inv_div] at hi
      calc
        ‖f a‖ * ‖ψ a - z‖⁻¹ ≤ ‖f a‖ * (2 / ‖z‖) :=
          mul_le_mul_of_nonneg_left hi (norm_nonneg _)
        _ = _ := mul_comm _ _
    _ = _ := integral_const_mul _ _

theorem tendsto_cauchyAlong_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hf : Integrable f μ) {R : ℝ}
    (hR : ∀ᵐ a ∂μ, ‖ψ a‖ ≤ R) :
    Tendsto (cauchyAlong μ ψ f) (cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun z : ℂ => (2 / ‖z‖) * ∫ a, ‖f a‖ ∂μ)
      (cobounded ℂ) (𝓝 0) := by
    have hh : Tendsto (fun z : ℂ => 2 / ‖z‖) (cobounded ℂ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop
    simpa using hh.mul_const (∫ a, ‖f a‖ ∂μ)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  have he : ∀ᶠ z : ℂ in cobounded ℂ, max (2 * R) 1 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he] with z hz
  exact norm_cauchyAlong_le hf hR ((le_max_left _ _).trans hz)
    (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz))

#print axioms tendsto_cauchyAlong_zero

theorem integrable_mul_bounded_source {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ) {R : ℝ}
    (hR : ∀ᵐ a ∂μ, ‖ψ a‖ ≤ R) : Integrable (fun a => f a * ψ a) μ := by
  apply (hf.norm.mul_const R).mono' (hf.aestronglyMeasurable.mul hψ)
  filter_upwards [hR] with a ha
  change ‖f a * ψ a‖ ≤ ‖f a‖ * R
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

theorem cauchyAlong_first_identity {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ) {R : ℝ}
    (hR : ∀ᵐ a ∂μ, ‖ψ a‖ ≤ R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) (hz0 : 0 < ‖z‖) :
    z * cauchyAlong μ ψ f z = cauchyAlong μ ψ (fun a => f a * ψ a) z - ∫ a, f a ∂μ := by
  have hsep : ∀ᵐ a ∂μ, ‖z‖ / 2 ≤ ‖ψ a - z‖ := by
    filter_upwards [hR] with a ha
    have ht : ‖z‖ ≤ ‖z - ψ a‖ + ‖ψ a‖ := by
      calc
        ‖z‖ = ‖(z - ψ a) + ψ a‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at ht
    linarith
  have hfi := integrable_mul_bounded_source hψ hf hR
  have hc := integrable_cauchyAlong hψ hfi (by positivity : 0 < ‖z‖ / 2) hsep
  unfold cauchyAlong
  rw [← integral_const_mul, ← integral_sub hc hf]
  apply integral_congr_ae
  filter_upwards [hsep] with a ha
  have hne : ψ a - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ha)
  field_simp
  ring

theorem tendsto_mul_cauchyAlong {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ) {R : ℝ}
    (hR : ∀ᵐ a ∂μ, ‖ψ a‖ ≤ R) :
    Tendsto (fun z => z * cauchyAlong μ ψ f z) (cobounded ℂ) (𝓝 (-∫ a, f a ∂μ)) := by
  have hfψ := integrable_mul_bounded_source hψ hf hR
  have hh : Tendsto (fun z : ℂ => cauchyAlong μ ψ (fun a => f a * ψ a) z - ∫ a, f a ∂μ)
      (cobounded ℂ) (𝓝 (-∫ a, f a ∂μ)) := by
    simpa using (tendsto_cauchyAlong_zero hfψ hR).sub_const (∫ a, f a ∂μ)
  apply hh.congr'
  have he : ∀ᶠ z : ℂ in cobounded ℂ, max (2 * R) 1 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he] with z hz
  exact (cauchyAlong_first_identity hψ hf hR ((le_max_left _ _).trans hz)
    (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz))).symm

#print axioms tendsto_mul_cauchyAlong

end CatalanCore.Uniform.Decay.Machine.RH.Beta
