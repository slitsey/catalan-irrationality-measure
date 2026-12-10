module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Cauchy

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Complex

theorem log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    log (-z) = log z - Real.pi * I := by
  apply Complex.ext <;>
    simp [Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]

theorem log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    log (-z) = log z + Real.pi * I := by
  apply Complex.ext <;>
    simp [Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]

theorem integral_real_sub_inv (a b : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (∫ x in a..b, ((x : ℂ) - z)⁻¹) = log ((b : ℂ) - z) - log ((a : ℂ) - z) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => log ((y : ℂ) - z))
      (((x : ℂ) - z)⁻¹) x := by
    have hc : HasDerivAt (fun y : ℝ => (y : ℂ) - z) (1 : ℂ) x := by
      simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt.sub_const z
    simpa only [one_div] using hc.clog_real (Or.inr (by simpa using hz))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
  exact ((Complex.continuous_ofReal.sub continuous_const).inv₀
    (real_sub_ne_zero hz)).intervalIntegrable a b

noncomputable def logContinuation (a b : ℝ) (z : ℂ) : ℂ :=
  log ((b : ℂ) - z) - log (z - (a : ℂ)) + Real.pi * I

theorem integral_real_sub_inv_upper (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (∫ x in a..b, ((x : ℂ) - z)⁻¹) = logContinuation a b z := by
  rw [integral_real_sub_inv a b (ne_of_gt hz),
    show (a : ℂ) - z = -(z - (a : ℂ)) by ring,
    log_neg_of_im_pos (by simpa using hz)]
  unfold logContinuation
  ring

theorem integral_real_sub_inv_lower (a b : ℝ) {z : ℂ} (hz : z.im < 0) :
    (∫ x in a..b, ((x : ℂ) - z)⁻¹) + 2 * Real.pi * I = logContinuation a b z := by
  rw [integral_real_sub_inv a b (ne_of_lt hz),
    show (a : ℂ) - z = -(z - (a : ℂ)) by ring,
    log_neg_of_im_neg (by simpa using hz)]
  unfold logContinuation
  ring

theorem analyticAt_logContinuation {a b x : ℝ} (ha : a < x) (hb : x < b) :
    AnalyticAt ℂ (logContinuation a b) (x : ℂ) := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => log ((b : ℂ) - z)) (x : ℂ) :=
    (analyticAt_const.sub analyticAt_id).clog (Or.inl (by simpa using sub_pos.mpr hb))
  have h₂ : AnalyticAt ℂ (fun z : ℂ => log (z - (a : ℂ))) (x : ℂ) :=
    (analyticAt_id.sub analyticAt_const).clog (Or.inl (by simpa using sub_pos.mpr ha))
  exact (h₁.sub h₂).add analyticAt_const

#print axioms integral_real_sub_inv_upper
#print axioms integral_real_sub_inv_lower

end CatalanCore.Uniform.Decay.Machine.RH.Beta
