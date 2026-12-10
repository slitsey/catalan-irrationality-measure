module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.PotentialIntegral
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Complex
open CatalanMeasure.Parametric
namespace Curve
variable {P : Parameters} (C : Curve P)

noncomputable def rowBandPotential (η : ℝ) (z : ℂ) : ℝ :=
  correctedPotential (fun w => C.g 0 w - C.g 2 w)
    (-(P.g0 / P.n0 : ℝ)) (P.h0 / P.n0)
    (-((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ)) η z

noncomputable def columnBandPotential (η : ℝ) (z : ℂ) : ℝ :=
  correctedPotential (fun w => C.g 2 w - C.g 3 w) 0 (P.q0 / P.n0) (P.b0 / P.n0) η z

theorem continuous_rowBandPotential {η : ℝ} (hη : 0 < η) : Continuous (C.rowBandPotential η) :=
  continuous_correctedPotential ((C.g_cont 0).sub (C.g_cont 2)) hη

theorem continuous_columnBandPotential {η : ℝ} (hη : 0 < η) : Continuous (C.columnBandPotential η) :=
  continuous_correctedPotential ((C.g_cont 2).sub (C.g_cont 3)) hη

theorem hasDerivAt_row_difference {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => C.g 0 w - C.g 2 w)
      (C.y 0 z - C.y 2 z - ((-(P.g0 / P.n0 : ℝ)) : ℂ) / Beta.sqUpper z -
        ((P.h0 / P.n0 : ℝ) : ℂ) / (z - 1) -
        ((-((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ)) : ℂ) / z) z := by
  convert (C.g_deriv 0 z hz).sub (C.g_deriv 2 z hz) using 1 <;> simp [Beta.sqUpper_eq_sq hz.le] <;> ring

theorem hasDerivAt_column_difference {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => C.g 2 w - C.g 3 w)
      (C.y 2 z - C.y 3 z - (0 : ℂ) / Beta.sqUpper z -
        ((P.q0 / P.n0 : ℝ) : ℂ) / (z - 1) - ((P.b0 / P.n0 : ℝ) : ℂ) / z) z := by
  convert (C.g_deriv 2 z hz).sub (C.g_deriv 3 z hz) using 1 <;> simp <;> ring

/-- On real points away from the two fixed poles, the continuous row potential
agrees with the original row phase whenever the regularization is inactive. -/
theorem rowBandPotential_real {η x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hnorm : η ≤ ‖(x : ℂ)‖) (hnorm1 : η ≤ ‖(x : ℂ) - 1‖) :
    C.rowBandPotential η x = C.rowPhase x := by
  have hlog : Real.log |1 - 1 / x| = Real.log |x - 1| - Real.log |x| := by
    rw [show (1 : ℝ) - 1 / x = (x - 1) / x by field_simp [hx0] <;> ring, abs_div,
      Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hx1)) (abs_ne_zero.mpr hx0)]
  unfold rowBandPotential correctedPotential rowPhase
  rw [upperFold_eq (show 0 ≤ (x : ℂ).im by simp),
    regularizedLogNorm_eq hnorm1, regularizedLogNorm_eq hnorm,
    Beta.sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp), hlog]
  rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.norm_real, Real.norm_eq_abs, Beta.z₂]
  push_cast
  ring

theorem columnBandPotential_real {η x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hnorm : η ≤ ‖(x : ℂ)‖) (hnorm1 : η ≤ ‖(x : ℂ) - 1‖) :
    C.columnBandPotential η x = C.colPhase x := by
  unfold columnBandPotential correctedPotential colPhase
  rw [upperFold_eq (show 0 ≤ (x : ℂ).im by simp),
    regularizedLogNorm_eq hnorm1, regularizedLogNorm_eq hnorm]
  rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.norm_real, Real.norm_eq_abs, zero_mul, add_zero,
    abs_of_pos hx.1, abs_of_neg (sub_neg.mpr hx.2)]
  rw [neg_sub]
  ring

theorem rowBandPotential_integral {η e : ℝ} (hη : 0 < η)
    (hmeet : MeetAt (1 / 2) e (C.y 0) (C.y 2)) {z : ℂ} (hz : 0 < z.im)
    (hnorm : ∀ t ∈ Ioo (0 : ℝ) 1,
      η < ‖(e : ℂ) + (t : ℂ) * (z - e)‖ ∧ η < ‖(e : ℂ) + (t : ℂ) * (z - e) - 1‖) :
    (∫ t : ℝ in (0 : ℝ)..1, (z - e) *
      (C.y 0 ((e : ℂ) + (t : ℂ) * (z - e)) - C.y 2 ((e : ℂ) + (t : ℂ) * (z - e)))).re =
      C.rowBandPotential η z - C.rowBandPotential η e := by
  exact correctedPotential_segment_integral (f := fun w => C.g 0 w - C.g 2 w)
    (y₀ := C.y 0) (y₁ := C.y 2) (α := -(P.g0 / P.n0 : ℝ)) (β := P.h0 / P.n0)
    (κ := -((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ))
    ((C.g_cont 0).sub (C.g_cont 2)) hη hmeet
    (C.y_holo 0) (C.y_holo 2) (fun w hw => by convert C.hasDerivAt_row_difference hw using 1 <;> simp only [Complex.ofReal_neg]) hz hnorm

theorem columnBandPotential_integral {η e : ℝ} (hη : 0 < η)
    (hmeet : MeetAt (1 / 2) e (C.y 2) (C.y 3)) {z : ℂ} (hz : 0 < z.im)
    (hnorm : ∀ t ∈ Ioo (0 : ℝ) 1,
      η < ‖(e : ℂ) + (t : ℂ) * (z - e)‖ ∧ η < ‖(e : ℂ) + (t : ℂ) * (z - e) - 1‖) :
    (∫ t : ℝ in (0 : ℝ)..1, (z - e) *
      (C.y 2 ((e : ℂ) + (t : ℂ) * (z - e)) - C.y 3 ((e : ℂ) + (t : ℂ) * (z - e)))).re =
      C.columnBandPotential η z - C.columnBandPotential η e := by
  exact correctedPotential_segment_integral (f := fun w => C.g 2 w - C.g 3 w)
    (y₀ := C.y 2) (y₁ := C.y 3) (α := 0) (β := P.q0 / P.n0) (κ := P.b0 / P.n0)
    ((C.g_cont 2).sub (C.g_cont 3)) hη hmeet
    (C.y_holo 2) (C.y_holo 3) (fun w hw => C.hasDerivAt_column_difference hw) hz hnorm

end Curve
end CatalanCore.Uniform.Decay.Machine.RH




