module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set

noncomputable def cauchy (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, f x * ((x : ℂ) - z)⁻¹

theorem real_sub_ne_zero {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at hi
  exact hz hi

theorem norm_real_sub_inv_le {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (abs_pos.mpr hz)
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
    Complex.abs_im_le_norm ((x : ℂ) - z)

theorem integrable_cauchy {f : ℝ → ℂ} (hf : Integrable f) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ => f x * ((x : ℂ) - z)⁻¹) := by
  have hc : Continuous (fun x : ℝ => ((x : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ (real_sub_ne_zero hz)
  apply (hf.norm.mul_const (|z.im|⁻¹)).mono'
    (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖f x * ((x : ℂ) - z)⁻¹‖ ≤ ‖f x‖ * |z.im|⁻¹
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_real_sub_inv_le hz x) (norm_nonneg _)

theorem hasDerivAt_cauchy {f : ℝ → ℂ} (hf : Integrable f) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (cauchy f) (∫ x : ℝ, f x * (((x : ℂ) - z)⁻¹) ^ 2) z := by
  let s : Set ℂ := {w | |z.im| / 2 < |w.im|}
  have hs : s ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds
    (by dsimp [s]; have := abs_pos.mpr hz; linarith)
  have him : ∀ w ∈ s, w.im ≠ 0 := by
    intro w hw
    have hp : 0 < |w.im| := lt_trans (by positivity : 0 < |z.im| / 2) hw
    exact abs_pos.mp hp
  have hder (x : ℝ) (w : ℂ) (hw : w ∈ s) :
      HasDerivAt (fun v : ℂ => f x * ((x : ℂ) - v)⁻¹)
        (f x * (((x : ℂ) - w)⁻¹) ^ 2) w := by
    simpa only [Pi.sub_apply, Pi.inv_apply, id_eq, sub_zero, zero_sub, neg_neg,
      mul_one, one_mul, div_eq_mul_inv, inv_pow] using
      (((hasDerivAt_const w (x : ℂ)).sub (hasDerivAt_id w)).inv
        (real_sub_ne_zero (him w hw) x)).const_mul (f x)
  have hmeas (w : ℂ) (hw : w ∈ s) :
      AEStronglyMeasurable (fun x : ℝ => f x * ((x : ℂ) - w)⁻¹) :=
    (integrable_cauchy hf (him w hw)).aestronglyMeasurable
  have hm' : AEStronglyMeasurable
      (fun x : ℝ => f x * (((x : ℂ) - z)⁻¹) ^ 2) :=
    hf.aestronglyMeasurable.mul
      (((Complex.continuous_ofReal.sub continuous_const).inv₀ (real_sub_ne_zero hz)).pow 2).aestronglyMeasurable
  have hbound : ∀ x : ℝ, ∀ w ∈ s,
      ‖f x * (((x : ℂ) - w)⁻¹) ^ 2‖ ≤ ‖f x‖ * (|z.im| / 2)⁻¹ ^ 2 := by
    intro x w hw
    rw [norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_real_sub_inv_le (him w hw) x).trans
      (inv_anti₀ (by positivity : 0 < |z.im| / 2) hw.le)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.eventually_of_mem hs hmeas) (integrable_cauchy hf hz) hm'
    (ae_of_all _ hbound) (hf.norm.mul_const _) (ae_of_all _ hder)).2

theorem differentiableOn_cauchy {f : ℝ → ℂ} (hf : Integrable f) :
    DifferentiableOn ℂ (cauchy f) {z | z.im ≠ 0} :=
  fun _ hz => (hasDerivAt_cauchy hf hz).differentiableAt.differentiableWithinAt

#print axioms hasDerivAt_cauchy

end CatalanCore.Uniform.Decay.Machine.RH.Beta
