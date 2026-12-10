module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PrimitiveLog
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.GaugeReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.GaugeCenters
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PhaseSums
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealRoots
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.RootAnalytic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric CatalanMeasure.Parametric

/-- The shared seam sums determine the three regular imaginary traces on the left band. -/
theorem left_phase_imaginary {P : Parameters} (C : Curve P) {x : ℝ} (hx : x ∈ C.interval 1) :
    (C.g 0 x).im + (C.g 2 x).im = Real.pi ∧ (C.g 1 x).im = 0 ∧ (C.g 3 x).im = -Real.pi := by
  have h0 := Seams.g_im_sums C 1 x hx 0
  have h1 := Seams.g_im_sums C 1 x hx 1
  have h3 := Seams.g_im_sums C 1 x hx 3
  have ha := Seams.angle_negative_ray hx.2
  simp [Seams.sums, Ends.sheet, Equiv.swap_apply_def, Seams.coefficient, ha] at h0 h1 h3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The analytic phase gauges have constant imaginary traces next to the hard endpoint. -/
theorem CurveData.gauge_imaginary_trace {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ x : ℝ in 𝓝[<] (-1),
      (X.S₀ x).im = Real.pi ∧ (X.S₁ x).im = 0 ∧ (X.S₃ x).im = -Real.pi := by
  obtain ⟨r, hr, hblog⟩ := Metric.eventually_nhds_iff.mp X.primitive_log
  have hU : ∀ᶠ x : ℝ in 𝓝 (-1), (x : ℂ) ∈ X.U := by
    exact ofReal_tendsto_neg_one.eventually (X.open_set.mem_nhds X.center)
  have hball : ∀ᶠ x : ℝ in 𝓝 (-1), (x : ℂ) ∈ ball (-1 : ℂ) r := by
    exact ofReal_tendsto_neg_one.eventually (ball_mem_nhds (-1 : ℂ) hr)
  filter_upwards [nhdsWithin_le_nhds hU, nhdsWithin_le_nhds hball,
    nhdsWithin_le_nhds (lt_mem_nhds C.order.1), self_mem_nhdsWithin] with x hxU hxb hxu hxl
  have hxI : x ∈ C.interval 1 := ⟨hxu, hxl⟩
  have hq : AnalyticAt ℂ Beta.z₂ (x : ℂ) :=
    analyticAt_id.fun_add (Weights.sq_analyticAt_left_real x hxl)
  have hslit : -Beta.z₂ (x : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simpa only [Complex.neg_re] using neg_pos.mpr (Seams.z₂_re_neg hxl))
  have hlog := hq.neg.clog hslit
  have hlogim : (Complex.log (-Beta.z₂ (x : ℂ))).im = 0 := by
    rw [Seams.z₂_real_exterior (Or.inl hxl), ← Complex.ofReal_neg, Complex.log_im]
    exact Complex.arg_ofReal_of_nonneg (neg_nonneg.mpr (Seams.z₂_re_neg hxl).le)
  have hGc (a : Fin 4) := C.g_cont a (x : ℂ) (by simp : 0 ≤ (x : ℂ).im)
  have hscale : ContinuousWithinAt (fun z : ℂ => ((P.g0 / P.n0 : ℝ) : ℂ) * Complex.log (-Beta.z₂ z))
      {z : ℂ | 0 ≤ z.im} (x : ℂ) := continuousWithinAt_const.mul hlog.continuousAt.continuousWithinAt
  have he : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im →
      X.S₀ z = C.g 0 z + C.g 2 z - (P.g0 / P.n0 : ℝ) * Complex.log (-Beta.z₂ z) ∧
      X.S₁ z = C.g 1 z + (P.g0 / P.n0 : ℝ) * Complex.log (-Beta.z₂ z) ∧ X.S₃ z = C.g 3 z := by
    filter_upwards [isOpen_ball.mem_nhds hxb, X.open_set.mem_nhds hxU] with z hb hz him
    have hB := hblog hb him
    have hu := X.upper z hz him
    exact ⟨by simpa only [hB] using hu.2.2.2.2.1,
      by simpa only [hB] using hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1⟩
  have hS0 := upper_germ_value (by simp : (x : ℂ).im = 0)
    (X.analytic (x : ℂ) hxU).2.2.2.1.continuousAt.continuousWithinAt
    (((hGc 0).add (hGc 2)).sub hscale) (he.mono fun z hz him => (hz him).1)
  have hS1 := upper_germ_value (by simp : (x : ℂ).im = 0)
    (X.analytic (x : ℂ) hxU).2.2.2.2.1.continuousAt.continuousWithinAt
    ((hGc 1).add hscale) (he.mono fun z hz him => (hz him).2.1)
  have hS3 := upper_germ_value (by simp : (x : ℂ).im = 0)
    (X.analytic (x : ℂ) hxU).2.2.2.2.2.continuousAt.continuousWithinAt
    (hGc 3) (he.mono fun z hz him => (hz him).2.2)
  obtain ⟨h0, h1, h3⟩ := left_phase_imaginary C hxI
  rw [hS0, hS1, hS3]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    zero_mul, zero_add, hlogim, mul_zero, sub_zero, add_zero]
  exact ⟨h0, h1, h3⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
