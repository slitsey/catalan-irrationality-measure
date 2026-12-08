module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Analytic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex

theorem projection_factor (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) :
    (CoverAux.projection ξ η w - (x : ℂ)) * w =
      ((η / 2 : ℝ) : ℂ) *
        ((w - (Primitive.w ξ η x : ℂ)) * (w + (Primitive.w ξ η x : ℂ)⁻¹)) := by
  let a := (Primitive.w ξ η x : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Primitive.w_positive ξ η x hη))
  have hw0 : w ≠ 0 := CoverAux.upper_ne_zero hw
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hrel : ((η / 2 : ℝ) : ℂ) * (a - a⁻¹) = (x : ℂ) - (ξ : ℂ) := by
    have hh := congrArg (fun r : ℝ => (r : ℂ)) (Primitive.w_sub_inv ξ η x hη)
    push_cast at hh ⊢
    change a - a⁻¹ = 2 * ((x : ℂ) - (ξ : ℂ)) / (η : ℂ) at hh
    rw [hh]
    field_simp [hη0]
    <;> ring
  change (CoverAux.projection ξ η w - (x : ℂ)) * w =
    ((η / 2 : ℝ) : ℂ) * ((w - a) * (w + a⁻¹))
  have he : ((η / 2 : ℝ) : ℂ) * ((w - a) * (w + a⁻¹)) =
      ((η / 2 : ℝ) : ℂ) * (w ^ 2 - 1) - ((x : ℂ) - (ξ : ℂ)) * w := by
    rw [← hrel]
    field_simp [ha]
    <;> ring
  rw [he]
  unfold CoverAux.projection
  field_simp [hw0]
  <;> ring

theorem projection_log_derivative (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) :
    (CoverAux.projection ξ η w - (x : ℂ)) *
      (((Primitive.w ξ η x : ℂ) + (Primitive.w ξ η x : ℂ)⁻¹) /
        ((w - (Primitive.w ξ η x : ℂ)) * (w + (Primitive.w ξ η x : ℂ)⁻¹))) =
      (Primitive.R ξ η x : ℂ) / w := by
  let a := (Primitive.w ξ η x : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Primitive.w_positive ξ η x hη))
  have hw0 : w ≠ 0 := CoverAux.upper_ne_zero hw
  have hn : w - a ≠ 0 := by
    intro hh
    have hi := congrArg Complex.im hh
    simp only [a, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at hi
    exact hw.ne' hi
  have hd : w + a⁻¹ ≠ 0 := ratio_den_ne_zero ξ η x hw
  have hsum : ((η / 2 : ℝ) : ℂ) * (a + a⁻¹) = (Primitive.R ξ η x : ℂ) := by
    have hh := congrArg (fun r : ℝ => (r : ℂ)) (Primitive.w_add_inv ξ η x hη)
    push_cast at hh ⊢
    change a + a⁻¹ = 2 * (Primitive.R ξ η x : ℂ) / (η : ℂ) at hh
    rw [hh]
    field_simp [Complex.ofReal_ne_zero.mpr hη.ne']
    <;> ring
  change (CoverAux.projection ξ η w - (x : ℂ)) * ((a + a⁻¹) / ((w - a) * (w + a⁻¹))) = _
  calc
    _ = ((CoverAux.projection ξ η w - (x : ℂ)) * w) * (a + a⁻¹) /
        (((w - a) * (w + a⁻¹)) * w) := by field_simp [hw0, hn, hd] <;> ring
    _ = (((η / 2 : ℝ) : ℂ) * ((w - a) * (w + a⁻¹))) * (a + a⁻¹) /
        (((w - a) * (w + a⁻¹)) * w) := by rw [projection_factor ξ η x hη hw]
    _ = (((η / 2 : ℝ) : ℂ) * (a + a⁻¹)) / w := by
      rw [show (((η / 2 : ℝ) : ℂ) * ((w - a) * (w + a⁻¹))) * (a + a⁻¹) =
        ((w - a) * (w + a⁻¹)) * (((η / 2 : ℝ) : ℂ) * (a + a⁻¹)) by ring]
      exact mul_div_mul_left _ _ (mul_ne_zero hn hd)
    _ = _ := by rw [hsum]

theorem term_hasDerivAt (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun v => (CoverAux.projection ξ η v - (x : ℂ)) *
      Complex.log (ratio ξ η x v))
      (CoverAux.zPrime η w * Complex.log (ratio ξ η x w) + (Primitive.R ξ η x : ℂ) / w) w := by
  have hd := ((CoverAux.hasDerivAt_projection ξ η hw).sub_const (x : ℂ)).fun_mul
    (log_ratio_hasDerivAt ξ η x hη hw)
  rwa [projection_log_derivative ξ η x hη hw] at hd

private theorem sum_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun v => (charges.map fun q => (q.2 : ℂ) *
      (CoverAux.projection ξ η v - (q.1 : ℂ)) * Complex.log (ratio ξ η q.1 v)).sum)
      ((charges.map fun q => (q.2 : ℂ) * (CoverAux.zPrime η w *
        Complex.log (ratio ξ η q.1 w) + (Primitive.R ξ η q.1 : ℂ) / w)).sum) w := by
  induction charges with
  | nil => simpa only [List.map_nil, List.sum_nil] using hasDerivAt_const w (0 : ℂ)
  | cons q qs ih =>
    simpa only [List.map_cons, List.sum_cons, mul_assoc] using
      ((term_hasDerivAt ξ η q.1 hη hw).const_mul (q.2 : ℂ)).fun_add ih

private theorem sum_derivative_eq (ξ η : ℝ) (charges : List (ℝ × ℝ)) (w : ℂ) :
    (charges.map fun q => (q.2 : ℂ) * (CoverAux.zPrime η w *
      Complex.log (ratio ξ η q.1 w) + (Primitive.R ξ η q.1 : ℂ) / w)).sum =
      CoverAux.zPrime η w * (charges.map fun q => (q.2 : ℂ) * Complex.log (ratio ξ η q.1 w)).sum +
      (Primitive.radicalMoment ξ η charges : ℂ) / w := by
  induction charges with
  | nil => simp [Primitive.radicalMoment]
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, Primitive.radicalMoment] at ih ⊢
    push_cast
    rw [ih]
    ring

/-- The radical moment cancels every extra term in the logarithmic primitive. -/
theorem potential_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hR : Primitive.radicalMoment ξ η charges = 0) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (potential ξ η charges) (phase ξ η charges w * CoverAux.zPrime η w) w := by
  have hd := (((CoverAux.hasDerivAt_projection ξ η hw).const_mul ((Real.pi : ℂ) * I)).fun_add
    (sum_hasDerivAt ξ η charges hη hw)).add_const (constant ξ η charges)
  rw [sum_derivative_eq, hR] at hd
  simp only [Complex.ofReal_zero, zero_div, add_zero] at hd
  convert hd using 1
  · rfl
  · unfold phase
    ring

#print axioms potential_hasDerivAt

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


