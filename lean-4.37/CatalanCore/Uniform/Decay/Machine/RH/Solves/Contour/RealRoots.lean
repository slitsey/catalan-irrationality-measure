module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Angle
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem sq_im_eq_zero_exterior {x : ℝ} (hx : x < -1 ∨ 1 < x) : (Beta.sq x).im = 0 := by
  have hs := Beta.sq_squared (x : ℂ)
  have hr : (Beta.sq x).re ^ 2 - (Beta.sq x).im ^ 2 = x ^ 2 - 1 := by
    simpa [pow_two, Complex.mul_re] using congrArg Complex.re hs
  have hi : 2 * (Beta.sq x).re * (Beta.sq x).im = 0 := by
    have h := congrArg Complex.im hs
    simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, mul_zero, zero_mul, add_zero, sub_zero] at h
    nlinarith
  have hp : 0 < x ^ 2 - 1 := by rcases hx with h | h <;> nlinarith
  have hre : (Beta.sq x).re ≠ 0 := by intro h; rw [h] at hr; nlinarith [sq_nonneg (Beta.sq x).im]
  exact (mul_eq_zero.mp hi).resolve_left (mul_ne_zero (by norm_num) hre)

theorem z₂_real_exterior {x : ℝ} (hx : x < -1 ∨ 1 < x) :
    Beta.z₂ x = ((Beta.z₂ x).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [Beta.z₂, sq_im_eq_zero_exterior hx]

theorem z₂_re_pos {x : ℝ} (hx : 1 < x) : 0 < (Beta.z₂ x).re := by
  have hi := sq_im_eq_zero_exterior (Or.inr hx)
  have hs := congrArg Complex.re (Beta.sq_squared (x : ℂ))
  have hr : (Beta.sq x).re ^ 2 = x ^ 2 - 1 := by simpa [pow_two, Complex.mul_re, hi] using hs
  have hq : (Beta.z₂ x).re ^ 2 - 2 * x * (Beta.z₂ x).re + 1 = 0 := by
    simp only [Beta.z₂, Complex.add_re, Complex.ofReal_re]
    nlinarith
  by_contra hn
  have hn' : (Beta.z₂ x).re ≤ 0 := le_of_not_gt hn
  have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by linarith) hn'
  nlinarith [sq_nonneg (Beta.z₂ x).re]

theorem z₂_re_neg {x : ℝ} (hx : x < -1) : (Beta.z₂ x).re < 0 := by
  have hi := sq_im_eq_zero_exterior (Or.inl hx)
  have hs := congrArg Complex.re (Beta.sq_squared (x : ℂ))
  have hr : (Beta.sq x).re ^ 2 = x ^ 2 - 1 := by simpa [pow_two, Complex.mul_re, hi] using hs
  have hq : (Beta.z₂ x).re ^ 2 - 2 * x * (Beta.z₂ x).re + 1 = 0 := by
    simp only [Beta.z₂, Complex.add_re, Complex.ofReal_re]
    nlinarith
  by_contra hn
  have hn' : 0 ≤ (Beta.z₂ x).re := le_of_not_gt hn
  have hm := mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by linarith) hn'
  nlinarith [sq_nonneg (Beta.z₂ x).re]

theorem angle_positive_ray {x : ℝ} (hx : 1 < x) : angle x = 0 := by
  rw [angle, Complex.log_im, z₂_real_exterior (Or.inr hx),
    Complex.arg_mul_ofReal _ (z₂_re_pos hx)]
  simp [Complex.arg]

theorem angle_negative_ray {x : ℝ} (hx : x < -1) : angle x = Real.pi := by
  have he : -Complex.I * Beta.z₂ x = ((-(Beta.z₂ x).re : ℝ) : ℂ) * Complex.I := by
    calc
      _ = -Complex.I * ((Beta.z₂ x).re : ℂ) := congrArg (fun z : ℂ => -Complex.I * z) (z₂_real_exterior (Or.inl hx))
      _ = _ := by push_cast; ring
  rw [angle, Complex.log_im, he, Complex.arg_ofReal_mul (neg_pos.mpr (z₂_re_neg hx))]
  simp [Complex.arg]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
