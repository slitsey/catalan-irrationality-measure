module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Joukowski

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Complex

namespace Beta

/-- The upper Joukowski root is purely imaginary inside the slit. -/
theorem sq_re_eq_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : (sq x).re = 0 := by
  have hs : sq (x : ℂ) ^ 2 = (x : ℂ) ^ 2 - 1 := by
    rw [← sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp)]
    exact sqUpper_sq x
  have hr : (sq (x : ℂ)).re ^ 2 - (sq (x : ℂ)).im ^ 2 = x ^ 2 - 1 := by
    simpa [pow_two, Complex.mul_re] using congrArg Complex.re hs
  have hi : (2 : ℝ) * (sq (x : ℂ)).re * (sq (x : ℂ)).im = 0 := by
    have hh := congrArg Complex.im hs
    simp only [pow_two, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, mul_zero, zero_mul, add_zero, sub_zero] at hh
    nlinarith [hh]
  have hneg : x ^ 2 - 1 < 0 := by
    nlinarith [mul_pos (show 0 < x + 1 by linarith [hx.1]) (show 0 < 1 - x by linarith [hx.2])]
  have him : (sq (x : ℂ)).im ≠ 0 := by
    intro he
    rw [he] at hr
    nlinarith [sq_nonneg (sq (x : ℂ)).re]
  rcases mul_eq_zero.mp hi with h | h
  · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · exact False.elim (him h)

/-- The exterior preimage has modulus one on the closed slit. -/
theorem norm_z₂_eq_one {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ‖z₂ x‖ = 1 := by
  rcases eq_or_lt_of_le hx.1 with he | hlo
  · rw [← he]
    norm_num [z₂, sq]
  rcases eq_or_lt_of_le hx.2 with he | hhi
  · rw [he]
    norm_num [z₂, sq]
  have hzero := sq_re_eq_zero ⟨hlo, hhi⟩
  have hs : sq (x : ℂ) ^ 2 = (x : ℂ) ^ 2 - 1 := by
    rw [← sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp)]
    exact sqUpper_sq x
  have hr : -(sq (x : ℂ)).im ^ 2 = x ^ 2 - 1 := by
    simpa [pow_two, Complex.mul_re, hzero] using congrArg Complex.re hs
  have hn : ‖z₂ x‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, z₂]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, hzero, add_zero, zero_add]
    nlinarith
  nlinarith [norm_nonneg (z₂ x)]

theorem log_norm_z₂_eq_zero {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.log ‖z₂ x‖ = 0 := by rw [norm_z₂_eq_one hx, Real.log_one]

theorem inv_sq_re_eq_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 / sq (x : ℂ)).re = 0 := by
  simp [div_eq_mul_inv, Complex.inv_re, sq_re_eq_zero hx]

end Beta
end CatalanCore.Uniform.Decay.Machine.RH

