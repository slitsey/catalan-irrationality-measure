module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Box

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Complex

private theorem sqrt_left_upper {z : ℂ} (hr : z.re < 0) (hi : 0 < z.im) :
    0 < (Complex.sqrt z).re ∧ (Complex.sqrt z).re < (Complex.sqrt z).im := by
  have hn : |z.re| < ‖z‖ := Complex.abs_re_lt_norm.mpr hi.ne'
  have hplus : 0 < (‖z‖ + z.re) / 2 := by linarith [neg_abs_le z.re]
  have hminus : (‖z‖ + z.re) / 2 < (‖z‖ - z.re) / 2 := by linarith
  have he := Complex.sqrt_eq_real_add_ite (a := z)
  simp only [if_pos hi.le, one_mul] at he
  rw [he]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    mul_one, sub_zero, zero_add, add_zero]
  exact ⟨Real.sqrt_pos.mpr hplus, Real.sqrt_lt_sqrt hplus.le hminus⟩

private theorem sqrt_product_left_upper {z v : ℂ} (hzr : z.re < 0) (hzi : 0 < z.im)
    (hvr : v.re < 0) (hvi : 0 < v.im) :
    (Complex.sqrt z * Complex.sqrt v).re < 0 ∧ 0 < (Complex.sqrt z * Complex.sqrt v).im := by
  obtain ⟨hz0, hzx⟩ := sqrt_left_upper hzr hzi
  obtain ⟨hv0, hvx⟩ := sqrt_left_upper hvr hvi
  have hzi' : 0 < (Complex.sqrt z).im := hz0.trans hzx
  have hvi' : 0 < (Complex.sqrt v).im := hv0.trans hvx
  simp only [Complex.mul_re, Complex.mul_im]
  constructor
  · exact sub_neg.mpr (mul_lt_mul hzx hvx.le hv0 hzi'.le)
  · positivity

private theorem pole_tip_quadrant (v : Numbers.Values) (hv : Numbers.Box v) :
    0 < (CoverAux.eval (coverData v).P ((v.xi : ℂ) + (v.eta : ℂ) * I)).re ∧
      0 < (CoverAux.eval (coverData v).P ((v.xi : ℂ) + (v.eta : ℂ) * I)).im := by
  obtain ⟨hxl, hxu, hel, heu, hvv⟩ := box_coarse v hv
  have hx : v.xi < 0 := by linarith
  have he : 0 < v.eta := by linarith
  have hg : (0 : ℝ) < Numbers.g := by norm_num [Numbers.g]
  have hxg : v.xi + (Numbers.g : ℝ) < 0 := by norm_num [Numbers.g] at *; linarith
  have hxe : v.xi ^ 2 - v.eta ^ 2 < 0 := by nlinarith
  have hx2 : (384 / 1000 : ℝ) ^ 2 ≤ v.xi ^ 2 := by nlinarith
  have he2 : v.eta ^ 2 ≤ (405 / 1000 : ℝ) ^ 2 := by nlinarith
  have hgx : 2 * (Numbers.g : ℝ) * (-(385 / 1000)) ≤ 2 * (Numbers.g : ℝ) * v.xi :=
    mul_le_mul_of_nonneg_left hxl (by positivity)
  have hn : 0 < 3 * v.xi ^ 2 + 2 * (Numbers.g : ℝ) * v.xi - v.eta ^ 2 := by
    have h : (0 : ℝ) < 3 * (384 / 1000) ^ 2 + 2 * (Numbers.g : ℝ) * (-(385 / 1000)) - (405 / 1000) ^ 2 := by norm_num [Numbers.g]
    linarith
  have hform : CoverAux.eval (coverData v).P ((v.xi : ℂ) + (v.eta : ℂ) * I) =
      ((v.xi : ℂ) + (v.eta : ℂ) * I) ^ 2 *
        ((v.xi : ℂ) + (v.eta : ℂ) * I + (Numbers.g : ℂ)) := by
    rw [coverData_P]
    simp [CoverAux.eval]
  rw [hform]
  have hre : ((((v.xi : ℂ) + (v.eta : ℂ) * I) ^ 2) *
      ((v.xi : ℂ) + (v.eta : ℂ) * I + (Numbers.g : ℂ))).re =
      (v.xi ^ 2 - v.eta ^ 2) * (v.xi + Numbers.g) - 2 * v.xi * v.eta ^ 2 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : ((((v.xi : ℂ) + (v.eta : ℂ) * I) ^ 2) *
      ((v.xi : ℂ) + (v.eta : ℂ) * I + (Numbers.g : ℂ))).im =
      v.eta * (3 * v.xi ^ 2 + 2 * (Numbers.g : ℝ) * v.xi - v.eta ^ 2) := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]
  exact ⟨sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos (by linarith : 2 * v.xi < 0) (sq_pos_of_pos he))
    (mul_nonneg_of_nonpos_of_nonpos hxe.le hxg.le)), mul_pos he hn⟩

theorem piValue_tip_re_neg (v : Numbers.Values) (hv : Numbers.Box v) :
    ((coverData v).piValue I).re < 0 := by
  obtain ⟨hxl, hxu, hel, heu, hvv⟩ := box_coarse v hv
  have he : 0 < v.eta := by linarith
  have he1 : (1 : ℝ) < Numbers.e := by norm_num [Numbers.e, Numbers.c]
  obtain ⟨hPre, hPim⟩ := pole_tip_quadrant v hv
  obtain ⟨hSre, hSim⟩ := sqrt_product_left_upper
    (z := (v.xi : ℂ) + (v.eta : ℂ) * I - 1)
    (v := (v.xi : ℂ) + (v.eta : ℂ) * I - (Numbers.e : ℂ))
    (by simp; linarith) (by simpa using he) (by simp; linarith) (by simpa using he)
  have hz : (coverData v).z I = (v.xi : ℂ) + (v.eta : ℂ) * I := by simp [CoverAux.Data.z, coverData]
  unfold CoverAux.Data.piValue
  rw [hz, mul_assoc, Complex.mul_re, show (coverData v).e = (Numbers.e : ℝ) from rfl]
  simp only [Complex.ofReal_ratCast]
  have h1 := mul_neg_of_pos_of_neg hPre hSre
  have h2 := mul_pos hPim hSim
  linarith

#print axioms piValue_tip_re_neg

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2


