module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

@[expose] public section

/-! # CR (cauchy-rep), curve-free core: the Cauchy transform and Liouville identification

This file is the part of the Cauchy representation that does not mention a curve:
* `cauchyTransform μ z = ∫ dμ(s) / (z - s)` is holomorphic off any closed set carrying `μ`;
* it tends to `0` at infinity when `μ` is finite and carried by a compact set;
* **Liouville identification** (`eq_cauchyTransform_of_ext`): a function holomorphic off a compact `K`,
  tending to `0` at infinity, whose difference with `cauchyTransform μ` extends to an entire function
  (the jump-free / removable-singularity content), equals `cauchyTransform μ` off `K`.

What the curve supplies (and what is NOT proved here) is recorded in `NOTES-pw.md`, "Group F". -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology Metric

/-- The Cauchy transform `z ↦ ∫ dμ(s) / (z - s)`. -/
noncomputable def cauchyTransform (μ : Measure ℂ) (z : ℂ) : ℂ := ∫ s, (z - s)⁻¹ ∂μ

/-- The Cauchy transform of a finite measure carried by a closed set `K` is holomorphic off `K`. -/
theorem cauchyTransform_hasDerivAt (μ : Measure ℂ) [IsFiniteMeasure μ] {K : Set ℂ}
    (hK : IsClosed K) (hμ : ∀ᵐ s ∂μ, s ∈ K) {z : ℂ} (hz : z ∉ K) :
    HasDerivAt (cauchyTransform μ) (∫ s, -(1 : ℂ) / (z - s) ^ 2 ∂μ) z := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hz
  have hδ2 : 0 < δ / 2 := by positivity
  have hfar : ∀ a ∈ K, ∀ x ∈ ball z (δ / 2), δ / 2 ≤ ‖x - a‖ := by
    intro a ha x hx
    have h1 : δ ≤ ‖z - a‖ := by
      by_contra h
      push Not at h
      exact (hball (by simpa [dist_eq_norm, norm_sub_rev] using h)) ha
    have h2 : ‖z - x‖ < δ / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hx
    have h3 : ‖z - a‖ ≤ ‖z - x‖ + ‖x - a‖ := by
      calc ‖z - a‖ = ‖(z - x) + (x - a)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hmeas : ∀ x : ℂ, AEStronglyMeasurable (fun a : ℂ => (x - a)⁻¹) μ := fun x =>
    ((measurable_const.sub measurable_id).inv).aestronglyMeasurable
  have hint : ∀ x : ℂ, x ∉ K → Integrable (fun a : ℂ => (x - a)⁻¹) μ := by
    intro x hx
    obtain ⟨δ', hδ', hb'⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx
    refine Integrable.mono' (integrable_const (δ'⁻¹)) (hmeas x) ?_
    filter_upwards [hμ] with a ha
    have : δ' ≤ ‖x - a‖ := by
      by_contra h
      push Not at h
      exact (hb' (by simpa [dist_eq_norm, norm_sub_rev] using h)) ha
    rw [norm_inv]
    exact inv_anti₀ hδ' this
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (x : ℂ) (a : ℂ) => (x - a)⁻¹) (x₀ := z) (s := ball z (δ / 2))
    (bound := fun _ => ((δ / 2)⁻¹) ^ 2) (F' := fun x a => -(1 : ℂ) / (x - a) ^ 2)
    (ball_mem_nhds z hδ2) (Eventually.of_forall hmeas) (hint z hz)
    (((measurable_const.neg).div ((measurable_const.sub measurable_id).pow_const 2)
      ).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · exact key.2
  · filter_upwards [hμ] with a ha x hx
    have h := hfar a ha x hx
    rw [norm_div, norm_neg, norm_one, norm_pow]
    have hpos : 0 < ‖x - a‖ := lt_of_lt_of_le hδ2 h
    rw [one_div]
    have : ‖x - a‖ ^ 2 ≥ (δ / 2) ^ 2 := by gcongr
    calc (‖x - a‖ ^ 2)⁻¹ ≤ ((δ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) this
      _ = ((δ / 2)⁻¹) ^ 2 := by rw [inv_pow]
  · filter_upwards [hμ] with a ha x hx
    have h := hfar a ha x hx
    have hne : x - a ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; linarith
    have := ((hasDerivAt_id x).sub_const a).inv hne
    exact this

theorem cauchyTransform_differentiableAt (μ : Measure ℂ) [IsFiniteMeasure μ] {K : Set ℂ}
    (hK : IsClosed K) (hμ : ∀ᵐ s ∂μ, s ∈ K) {z : ℂ} (hz : z ∉ K) :
    DifferentiableAt ℂ (cauchyTransform μ) z :=
  (cauchyTransform_hasDerivAt μ hK hμ hz).differentiableAt

theorem cauchyTransform_differentiableOn (μ : Measure ℂ) [IsFiniteMeasure μ] {K : Set ℂ}
    (hK : IsClosed K) (hμ : ∀ᵐ s ∂μ, s ∈ K) :
    DifferentiableOn ℂ (cauchyTransform μ) Kᶜ := fun _ hz =>
  (cauchyTransform_differentiableAt μ hK hμ hz).differentiableWithinAt

/-- The Cauchy transform of a finite measure carried by a bounded set decays like `μ(ℂ)/|z|`. -/
theorem cauchyTransform_norm_le (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ}
    (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) (hz0 : 0 < ‖z‖) :
    ‖cauchyTransform μ z‖ ≤ (2 / ‖z‖) * μ.real Set.univ := by
  unfold cauchyTransform
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [hμ] with s hs
  have h1 : ‖z‖ / 2 ≤ ‖z - s‖ := by
    have : ‖z‖ ≤ ‖z - s‖ + ‖s‖ := by
      calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  rw [norm_inv]
  have : (‖z - s‖)⁻¹ ≤ (‖z‖ / 2)⁻¹ := inv_anti₀ (by positivity) h1
  calc (‖z - s‖)⁻¹ ≤ (‖z‖ / 2)⁻¹ := this
    _ = 2 / ‖z‖ := by rw [inv_div]

theorem cauchyTransform_tendsto_zero (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ}
    (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) :
    Tendsto (cauchyTransform μ) (cocompact ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun z : ℂ => (2 / ‖z‖) * μ.real Set.univ) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun z : ℂ => 2 / ‖z‖) (cocompact ℂ) (𝓝 0) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop h1
    simpa using h2.mul_const (μ.real Set.univ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ z : ℂ in cocompact ℂ, max (2 * R) 1 ≤ ‖z‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with z hz
  exact cauchyTransform_norm_le μ hμ ((le_max_left _ _).trans hz)
    (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz))

/-- **Liouville identification.** Let `K` be compact, `G` holomorphic off `K` and tending to `0` at
infinity, and let `G - C[μ]` extend to an entire function (this is exactly the statement that `G`
and `C[μ]` have the same singular behaviour on `K`: no jump, removable ends). Then `G = C[μ]` off
`K`. -/
theorem eq_cauchyTransform_of_ext {K : Set ℂ} (hK : IsCompact K) (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) {G E : ℂ → ℂ}
    (hG : Tendsto G (cocompact ℂ) (𝓝 0)) (hE : Differentiable ℂ E)
    (hext : ∀ z ∉ K, E z = G z - cauchyTransform μ z) {z : ℂ} (hz : z ∉ K) :
    G z = cauchyTransform μ z := by
  have hT := cauchyTransform_tendsto_zero μ hμ
  have hEt : Tendsto E (cocompact ℂ) (𝓝 0) := by
    have h0 : Tendsto (fun w => G w - cauchyTransform μ w) (cocompact ℂ) (𝓝 0) := by
      simpa using hG.sub hT
    refine h0.congr' ?_
    filter_upwards [hK.compl_mem_cocompact] with w hw using (hext w hw).symm
  have := hE.apply_eq_of_tendsto_cocompact z hEt
  have h := hext z hz
  rw [this] at h
  exact (sub_eq_zero.mp h.symm)

end CatalanCore.Uniform.Decay.Machine
