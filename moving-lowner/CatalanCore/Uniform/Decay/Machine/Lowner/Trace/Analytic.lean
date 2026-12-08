module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Ratio

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Set

theorem projection_analyticAt (ξ η : ℝ) {w : ℂ} (hw : 0 < w.im) :
    AnalyticAt ℂ (CoverAux.projection ξ η) w := by
  have hw0 : w ≠ 0 := CoverAux.upper_ne_zero hw
  exact analyticAt_const.fun_add
    (analyticAt_const.fun_mul (analyticAt_id.fun_sub (analyticAt_id.inv hw0)))

theorem phase_analyticAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ (phase ξ η charges) w := by
  have hs : AnalyticAt ℂ (fun v =>
      (charges.map fun q => (q.2 : ℂ) * Complex.log (ratio ξ η q.1 v)).sum) w := by
    induction charges with
    | nil => simpa only [List.map_nil, List.sum_nil] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) w)
    | cons q qs ih =>
      simpa only [List.map_cons, List.sum_cons] using
        (analyticAt_const.fun_mul (log_ratio_analyticAt ξ η q.1 hη hw)).fun_add ih
  exact analyticAt_const.fun_add hs

theorem potential_analyticAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ (potential ξ η charges) w := by
  have hz := projection_analyticAt ξ η hw
  have hs : AnalyticAt ℂ (fun v =>
      (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η v - (q.1 : ℂ)) *
        Complex.log (ratio ξ η q.1 v)).sum) w := by
    induction charges with
    | nil => simpa only [List.map_nil, List.sum_nil] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) w)
    | cons q qs ih =>
      simpa only [List.map_cons, List.sum_cons] using
        ((analyticAt_const.fun_mul (hz.fun_sub analyticAt_const)).fun_mul
          (log_ratio_analyticAt ξ η q.1 hη hw)).fun_add ih
  exact ((analyticAt_const.fun_mul hz).fun_add hs).fun_add analyticAt_const

/-- The logarithm's derivative in the cover coordinate. -/
theorem log_ratio_hasDerivAt (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun v => Complex.log (ratio ξ η x v))
      (((Primitive.w ξ η x : ℂ) + (Primitive.w ξ η x : ℂ)⁻¹) /
        ((w - (Primitive.w ξ η x : ℂ)) * (w + (Primitive.w ξ η x : ℂ)⁻¹))) w := by
  let a := (Primitive.w ξ η x : ℂ)
  have hd : w + a⁻¹ ≠ 0 := ratio_den_ne_zero ξ η x hw
  have hn : w - a ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [a, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at hi
    exact (ne_of_gt hw) hi
  have hr : ratio ξ η x w ≠ 0 := div_ne_zero hn hd
  have hq : HasDerivAt (ratio ξ η x)
      (((w + a⁻¹) - (w - a)) / (w + a⁻¹) ^ 2) w := by
    change HasDerivAt (fun v : ℂ => (v - a) / (v + a⁻¹)) _ w
    simpa only [one_mul, mul_one, id_eq] using
      (((hasDerivAt_id w).sub_const a).fun_div ((hasDerivAt_id w).add_const a⁻¹) hd)
  have hl := hq.clog (ratio_mem_slitPlane ξ η x hη hw)
  convert hl using 1
  change (a + a⁻¹) / ((w - a) * (w + a⁻¹)) =
    (((w + a⁻¹) - (w - a)) / (w + a⁻¹) ^ 2) / ((w - a) / (w + a⁻¹))
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Primitive.w_positive ξ η x hη))
  field_simp [hn, hd, ha]
  <;> ring

#print axioms phase_analyticAt
#print axioms potential_analyticAt
#print axioms log_ratio_hasDerivAt

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


