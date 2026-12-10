module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Quadrant
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LocalOrder

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex

/-- At a simple meeting point, the primitive of the sheet difference is cubic
in the square-root coordinate. Only the upper boundary values are used. -/
theorem simple_meeting_primitive_factor {e : ℝ} {f y₀ y₁ : ℂ → ℂ}
    (hmeet : MeetAt (1 / 2) e y₀ y₁)
    (hfc : ∀ᶠ z in 𝓝 (e : ℂ), 0 ≤ z.im →
      ContinuousWithinAt f {v | 0 ≤ v.im} z)
    (hdf : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt f (y₁ z - y₀ z) z) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), 0 ≤ w.re → 0 ≤ w.im →
        f ((e : ℂ) + w ^ 2) - f e = w ^ 3 * A w := by
  obtain ⟨a, b, ha, hb, hb0, hsheet⟩ := hmeet
  let q : ℂ → ℂ := fun w => (e : ℂ) + w ^ 2
  have hqA : AnalyticAt ℂ q 0 := analyticAt_const.add (analyticAt_id.pow 2)
  have hqC : Continuous q := by dsimp [q]; fun_prop
  have hq0 : q 0 = e := by simp [q]
  have hqT : Tendsto q (𝓝 0) (𝓝 (e : ℂ)) := by simpa only [hq0] using hqC.tendsto 0
  have hmap : MapsTo q {w : ℂ | 0 ≤ w.re ∧ 0 ≤ w.im} {z | 0 ≤ z.im} := by
    intro w hw
    dsimp [q]
    simp only [Complex.add_im, Complex.ofReal_im, pow_two, Complex.mul_im, zero_add]
    nlinarith [mul_nonneg hw.1 hw.2]
  have hbc : AnalyticAt ℂ (fun w => b (q w)) 0 := by
    simpa only [Function.comp_def] using hb.comp_of_eq hqA hq0
  let B : ℂ → ℂ := fun w => -4 * b (q w)
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.mul hbc
  have hB0 : B 0 ≠ 0 := by simpa [B, hq0] using mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0) hb0
  let F : ℂ → ℂ := fun w => w ^ 2 * B w
  have hF : AnalyticAt ℂ F 0 := (analyticAt_id.pow 2).mul hB
  have hcont : ∀ᶠ w in 𝓝 (0 : ℂ), 0 ≤ w.re → 0 ≤ w.im →
      ContinuousWithinAt (f ∘ q) {v | 0 ≤ v.re ∧ 0 ≤ v.im} w := by
    filter_upwards [hqT.eventually hfc] with w hw hre him
    exact (hw (hmap ⟨hre, him⟩)).comp (f := q) hqC.continuousAt.continuousWithinAt hmap
  have hsheets : ∀ᶠ z in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im →
      y₀ z = a z + b z * (z - e) ^ (1 / 2 : ℂ) ∧
      y₁ z = a z - b z * (z - e) ^ (1 / 2 : ℂ) := by
    simpa only [nhdsWithin, Filter.eventually_inf_principal, mem_compl_iff, mem_singleton_iff] using hsheet
  have hder : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < w.re → 0 < w.im →
      HasDerivAt (f ∘ q) (F w) w := by
    filter_upwards [hqT.eventually hdf, hqT.eventually hsheets] with w hw hsheetw hre him
    have himq : 0 < (q w).im := by
      dsimp [q]
      simp only [Complex.add_im, Complex.ofReal_im, pow_two, Complex.mul_im, zero_add]
      nlinarith [mul_pos hre him]
    have hneq : q w ≠ (e : ℂ) := by intro he; simpa [he] using himq
    have hy := hsheetw hneq himq.le
    have hqd : HasDerivAt q (2 * w) w := by
      convert (((hasDerivAt_id w).pow 2).const_add (e : ℂ)) using 1
      · ext v
        rfl
      · simp
    have hd := (hw himq).comp w hqd
    convert hd using 1
    dsimp [F, B, q] at hy ⊢
    rw [hy.1, hy.2]
    have hsqrt : (w ^ 2) ^ (1 / 2 : ℂ) = w := by
      simpa only [one_div] using Complex.sq_cpow_two_inv hre
    simp only [add_sub_cancel_left, hsqrt]
    ring
  obtain ⟨G, hG, hDG, heq⟩ := exists_analytic_quadrant_extension hcont hF hder
  obtain ⟨A, hA, hA0, hfactor⟩ := analytic_primitive_factor (m := 2) hG hB hB0 hDG
  have hzero : f e = G 0 := by simpa only [Function.comp_apply, hq0] using heq.self_of_nhds (by simp) (by simp)
  refine ⟨A, hA, hA0, ?_⟩
  filter_upwards [heq, hfactor] with w hw hfw hre him
  rw [← hw hre him, ← hzero] at hfw
  exact hfw

end CatalanCore.Uniform.Decay.Machine.RH


