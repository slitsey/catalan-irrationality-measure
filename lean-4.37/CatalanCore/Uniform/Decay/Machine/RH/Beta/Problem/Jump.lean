module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.SlopeIntegral
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.JumpLog

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Complex

noncomputable def intervalCauchy (f : ℂ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ t in a..b, f (t : ℂ) * ((t : ℂ) - z)⁻¹

noncomputable def intervalContinuation (f : ℂ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  (∫ t in Icc a b, dslope f (t : ℂ) z) + f z * logContinuation a b z

theorem intervalCauchy_decomposition {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) {a b : ℝ} (hle : a ≤ b)
    (hab : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) {z : ℂ} (hz : z.im ≠ 0) :
    intervalCauchy f a b z = (∫ t in Icc a b, dslope f (t : ℂ) z) +
      f z * (∫ t in a..b, ((t : ℂ) - z)⁻¹) := by
  have hc : ContinuousOn (fun t : ℝ => f (t : ℂ)) (Icc a b) :=
    hf.continuousOn.comp Complex.continuous_ofReal.continuousOn hab
  have hi : Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ (real_sub_ne_zero hz)
  have hC : IntervalIntegrable (fun t : ℝ => f (t : ℂ) * ((t : ℂ) - z)⁻¹)
      volume a b := (hc.mul hi.continuousOn).intervalIntegrable_of_Icc hle
  have hI : IntervalIntegrable (fun t : ℝ => ((t : ℂ) - z)⁻¹) volume a b :=
    hi.intervalIntegrable a b
  have heq : (fun t : ℝ => dslope f (t : ℂ) z) = fun t : ℝ =>
      f (t : ℂ) * ((t : ℂ) - z)⁻¹ - f z * ((t : ℂ) - z)⁻¹ := by
    funext t
    rw [dslope_symm f (t : ℂ) z,
      dslope_of_ne f (sub_ne_zero.mp (real_sub_ne_zero hz t)), slope_def_field]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, heq,
    intervalIntegral.integral_sub hC (hI.const_mul (f z)),
    intervalIntegral.integral_const_mul]
  unfold intervalCauchy
  ring

theorem analyticAt_intervalContinuation {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {L : NNReal} (hL : LipschitzOnWith L f U)
    {a b x : ℝ} (hab : ∀ t ∈ Icc a b, (t : ℂ) ∈ U)
    (ha : a < x) (hb : x < b) (hx : (x : ℂ) ∈ U) :
    AnalyticAt ℂ (intervalContinuation f a b) (x : ℂ) := by
  have hrem := (differentiableOn_integral_dslope hU hf hL hab).analyticAt (hU.mem_nhds hx)
  exact hrem.add ((hf x hx).mul (analyticAt_logContinuation ha hb))

/-- The unnormalised Cauchy transform of an analytic density has jump `2πi f`.
The continuation uses the upper value and the lower value plus the jump. -/
theorem intervalCauchy_jump {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {L : NNReal} (hL : LipschitzOnWith L f U)
    {a b x : ℝ} (hab : ∀ t ∈ Icc a b, (t : ℂ) ∈ U)
    (ha : a < x) (hb : x < b) (hx : (x : ℂ) ∈ U) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → intervalCauchy f a b z = F z) ∧
      (z.im < 0 → intervalCauchy f a b z + 2 * Real.pi * I * f z = F z) := by
  refine ⟨intervalContinuation f a b, analyticAt_intervalContinuation hU hf hL hab ha hb hx, ?_⟩
  intro z
  constructor
  · intro hz
    rw [intervalCauchy_decomposition hf (le_of_lt (ha.trans hb)) hab (ne_of_gt hz),
      integral_real_sub_inv_upper a b hz]
    rfl
  · intro hz
    have hd := intervalCauchy_decomposition hf (le_of_lt (ha.trans hb)) hab (ne_of_lt hz)
    have hj := integral_real_sub_inv_lower a b hz
    unfold intervalContinuation
    linear_combination hd + f z * hj

#print axioms intervalCauchy_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
