module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Moments
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BoundedProduct
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.OffRealExtension

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Bornology MeasureTheory Set

theorem neBot_cobounded_offReal : NeBot (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) := by
  apply hasBasis_cobounded_norm.inf_principal_neBot_iff.mpr
  intro R _
  refine ⟨((max R 0 + 1 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · change R ≤ ‖((max R 0 + 1 : ℝ) : ℂ) * Complex.I‖
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]
  · change (((max R 0 + 1 : ℝ) : ℂ) * Complex.I).im ≠ 0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, zero_mul, add_zero]
    positivity

theorem tendsto_lower_power_mul_zero {f : ℂ → ℂ} {n m : ℕ} (hm : m ≤ n)
    (hf : Tendsto (fun z => f z * z ^ n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0)) :
    Tendsto (fun z => f z * z ^ m)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hb : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}),
      ‖(z ^ (n - m))⁻¹‖ ≤ 1 := by
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually
      (eventually_ge_atTop (1 : ℝ))).filter_mono inf_le_left] with z hz
    rw [norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)
  apply (tendsto_mul_zero_of_norm_bound hf hb).congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro h; apply hz; simp [h]
  have hpow : z ^ n = z ^ m * z ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  change (f z * z ^ n) * (z ^ (n - m))⁻¹ = f z * z ^ m
  rw [hpow]
  field_simp

theorem cauchyAlong_moments_zero_of_decay {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ) {R : ℝ}
    (hR : ∀ᵐ a ∂μ, ‖ψ a‖ ≤ R) {n : ℕ}
    (hdecay : Tendsto (fun z => cauchyAlong μ ψ f z * z ^ n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0)) :
    ∀ c < n, (∫ a, f a * ψ a ^ c ∂μ) = 0 := by
  haveI := neBot_cobounded_offReal
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc
    have hzero : ∀ d < c, (∫ a, f a * ψ a ^ d ∂μ) = 0 :=
      fun d hd => ih d hd (lt_trans hd hc)
    have ht := (tendsto_pow_mul_cauchyAlong hψ hf hR c hzero).mono_left
      (show cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ from inf_le_left)
    have hs := tendsto_lower_power_mul_zero (show c + 1 ≤ n by omega) hdecay
    have hs' : Tendsto (fun z => z ^ (c + 1) * cauchyAlong μ ψ f z)
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
      simpa only [mul_comm] using hs
    have he : -(∫ a, f a * ψ a ^ c ∂μ) = 0 := tendsto_nhds_unique ht hs'
    exact neg_eq_zero.mp he

#print axioms cauchyAlong_moments_zero_of_decay

end CatalanCore.Uniform.Decay.Machine.RH.Beta
