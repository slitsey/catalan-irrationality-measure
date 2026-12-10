module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootContinuation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric
open CatalanCore.Uniform.Decay.Machine.RH

theorem sqrt_squared (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simpa only [Complex.sqrt] using Complex.cpow_ofNat_inv_pow z 2

theorem sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro hh
  have he := sqrt_squared z
  rw [hh, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  exact hz he.symm

theorem sqrt_neg_real {x : ℝ} (hx : 0 < x) :
    Complex.sqrt (-(x : ℂ)) = Complex.I * Complex.sqrt (x : ℂ) := by
  have hxn : -x < 0 := by linarith
  have hs : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by norm_num
  apply Complex.ext <;>
    simp only [Complex.sqrt, ← Complex.ofReal_neg, hs, Complex.cpow_ofReal_re,
      Complex.cpow_ofReal_im, Complex.arg_ofReal_of_neg hxn,
      Complex.arg_ofReal_of_nonneg hx.le, Real.norm_eq_abs, abs_of_pos hx,
      abs_of_neg hxn, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_div_assoc, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, zero_sub, zero_add,
      mul_one, Real.cos_zero, Real.sin_zero, neg_neg, Real.norm_eq_abs, Complex.norm_real] <;>
      simp only [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two, mul_zero, mul_one, neg_zero]

theorem sqrt_neg_upper {z : ℂ} (hre : 0 < z.re) (him : z.im ≤ 0) :
    Complex.sqrt (-z) = Complex.I * Complex.sqrt z := by
  rcases lt_or_eq_of_le him with h | h
  · exact Beta.sqrt_neg_of_im_neg h
  · have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
    rw [he]
    exact sqrt_neg_real hre

theorem upper_sqrt_germ {e x : ℝ} (hx : x ≠ e) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q (x : ℂ) ∧ q x ≠ 0 ∧
      ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → Complex.sqrt (z - e) = q z := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · let q : ℂ → ℂ := fun z => Complex.I * Complex.sqrt ((e : ℂ) - z)
    have hq : AnalyticAt ℂ q (x : ℂ) := analyticAt_const.mul
      (Beta.analyticAt_sqrt_comp (analyticAt_const.sub analyticAt_id) (Or.inl (by simp; linarith)))
    have hq0 : q x ≠ 0 := mul_ne_zero Complex.I_ne_zero (sqrt_ne_zero (by
      intro he
      have hh := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hh
      linarith))
    refine ⟨q, hq, hq0, ?_⟩
    have hnear : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), z.re < e :=
      Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds hx)
    filter_upwards [hnear] with z hz him
    have he := sqrt_neg_upper (show 0 < ((e : ℂ) - z).re by simp; linarith)
      (show ((e : ℂ) - z).im ≤ 0 by simp; linarith)
    simpa only [neg_sub] using he
  · let q : ℂ → ℂ := fun z => Complex.sqrt (z - e)
    have hq : AnalyticAt ℂ q (x : ℂ) := Beta.analyticAt_sqrt_comp
      (analyticAt_id.sub analyticAt_const) (Or.inl (by simp; linarith))
    refine ⟨q, hq, sqrt_ne_zero ?_, Eventually.of_forall (fun z _ => rfl)⟩
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hh
    linarith

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
