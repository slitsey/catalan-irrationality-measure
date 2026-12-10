module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.SoftBranch
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensPrimitive
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensReal

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex
open CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- In the square-root coordinate at cb, the lens phase is the real part of a cubic times an analytic unit. -/
theorem lensPhase_cb_factor :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), 0 ≤ w.re → 0 ≤ w.im →
        C.lensPhase ((C.cb : ℂ) + w ^ 2) = (w ^ 3 * A w).re := by
  have hfc : ∀ᶠ z in 𝓝 (C.cb : ℂ), 0 ≤ z.im →
      ContinuousWithinAt (C.lensPrimitive C.cb) {v | 0 ≤ v.im} z := by
    filter_upwards [eventually_lensPrimitive_log_ratio C.cb] with z hz him
    exact C.continuousWithinAt_lensPrimitive C.cb him hz
  have hdf : ∀ᶠ z in 𝓝 (C.cb : ℂ), 0 < z.im →
      HasDerivAt (C.lensPrimitive C.cb) (C.y 1 z - C.y 0 z) z := by
    filter_upwards [eventually_lensPrimitive_log_ratio C.cb] with z hz him
    exact C.hasDerivAt_lensPrimitive C.cb him hz
  obtain ⟨A, hA, hA0, heq⟩ := simple_meeting_primitive_factor C.end_cb.1 hfc hdf
  refine ⟨A, hA, hA0, ?_⟩
  have hz0 : C.lensPhase (C.cb : ℂ) = 0 :=
    C.lensPhase_eq_zero_on_free C.cb ⟨le_rfl, by linarith [C.order.2.2.1]⟩
  filter_upwards [heq] with w hw hre him
  have hqim : 0 ≤ ((C.cb : ℂ) + w ^ 2).im := by
    simp only [Complex.add_im, Complex.ofReal_im, pow_two, Complex.mul_im, zero_add]
    nlinarith [mul_nonneg hre him]
  have hh := congrArg Complex.re (hw hre him)
  rw [Complex.sub_re, C.re_lensPrimitive C.cb hqim,
    C.re_lensPrimitive C.cb (show 0 ≤ (C.cb : ℂ).im by simp), hz0, sub_zero] at hh
  exact hh

end Curve
end CatalanCore.Uniform.Decay.Machine.RH
