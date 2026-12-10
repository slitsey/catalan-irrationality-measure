module
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowReal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PhaseSums
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FactorNorms
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem positive_polar_unique (r : ℝ) (hr : 0 ≤ r) (u z : ℂ)
    (hu : ‖u‖ = 1) (hz : z = (r : ℂ)*u) (hn : ‖z‖ = 1) : z = u := by
  have hh : r = 1 := by simpa [hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,hu] using hn
  simpa [hh] using hz

theorem exp_neg_nat_pi (n : ℕ) :
    Complex.exp ((-((n : ℝ)*Real.pi) : ℝ)*Complex.I) = (-1 : ℂ)^n := by
  have he : ((-((n : ℝ)*Real.pi) : ℝ) : ℂ)*Complex.I = (n : ℂ)*(-(Real.pi : ℂ)*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_natCast_mul]
  congr 1
  rw [neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num

/-- The nominal row factor on the positive band cancels exactly, including its phase. -/
theorem nominal_row_band_right {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {x : ℝ} (hx : x ∈ C.interval 7) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x)) *
      rowProduct (Beta.nominal P j) x = 1 := by
  have hm : 1 < C.m₁ := C.order.2.2.2.2.2.2.1
  have hx1 : 1 < x := lt_trans hm hx.1
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx1)
  have hphase := (C.real_signs hP).1 x (Or.inr hx)
  have hs := g_im_sums C 7 x hx 0
  have ha := angle_positive_ray hx1
  have him : (C.g 0 x).im + (C.g 2 x).im = 0 := by simpa [sums,Ends.sheet,Equiv.swap_apply_def,ha] using hs
  have hp := rowProduct_right (Beta.nominal P j) hx1
  have hz : Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x)) * rowProduct (Beta.nominal P j) x =
      ((Real.exp ((P.n0*j : ℝ)*((C.g 0 x).re-(C.g 2 x).re))*‖rowProduct (Beta.nominal P j) x‖ : ℝ) : ℂ) * 1 := by
    rw [exp_conjugate_sub,him]
    simp only [mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    conv_lhs => rw [hp]
    push_cast
    rfl
  apply positive_polar_unique _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) 1 _ (norm_one) hz
  rw [normalized_row_norm hP C j hx0 (ne_of_gt hx1),hphase,mul_zero,Real.exp_zero]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams


