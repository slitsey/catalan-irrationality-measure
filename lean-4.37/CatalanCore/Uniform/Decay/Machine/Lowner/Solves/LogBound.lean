module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux

open Set MeasureTheory
open CatalanCore.Decay.ComplexEnergy

theorem log_lipschitz_lower {a b d : ℝ} (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) :
    |Real.log a-Real.log b| ≤ |a-b|/d := by
  have h (a b : ℝ) (ha : d ≤ a) (hb : d ≤ b) (hab : a ≤ b) :
      Real.log b-Real.log a ≤ (b-a)/d := by
    have hap : 0 < a := hd.trans_le ha
    have hbp : 0 < b := hd.trans_le hb
    have hh := Real.log_le_sub_one_of_pos (div_pos hbp hap)
    rw [Real.log_div hbp.ne' hap.ne'] at hh
    have he : b/a-1 = (b-a)/a := by field_simp
    rw [he] at hh
    exact hh.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hd ha)
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hd.trans_le ha) hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h a b ha hb hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hd.trans_le hb) (le_of_not_ge hab))),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hab))]
    exact h b a hb ha (le_of_not_ge hab)

theorem log_norm_lipschitz_lower {a b : ℂ} {d : ℝ} (hd : 0 < d) (ha : d ≤ ‖a‖) (hb : d ≤ ‖b‖) :
    |Real.log ‖a‖-Real.log ‖b‖| ≤ ‖a-b‖/d :=
  (log_lipschitz_lower hd ha hb).trans ((div_le_div_iff_of_pos_right hd).mpr (abs_norm_sub_norm_le a b))

theorem centered_kernel_small {w : ℂ} (hw : ‖w‖ ≤ (1/2 : ℝ)) :
    |Real.log ‖1-w‖| ≤ 2*‖w‖ := by
  have hlo : (1/2 : ℝ) ≤ ‖1-w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    norm_num at this
    linarith
  have h := log_norm_lipschitz_lower (a := 1-w) (b := 1) (d := 1/2) (by norm_num) hlo (by norm_num)
  simpa [mul_comm] using h

theorem centered_kernel_decay {R : ℝ} (hR : 0 ≤ R) {z s : ℂ}
    (hz : max (2*R) 1 ≤ ‖z‖) (hs : ‖s‖ ≤ R) :
    |Real.log ‖z-s‖-Real.log ‖z‖| ≤ 2*R/‖z‖ := by
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hzR : 2*R ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hzp : 0 < ‖z‖ := by positivity
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hzp.ne'
  have hzs : z-s ≠ 0 := by
    intro he
    have : z = s := sub_eq_zero.mp he
    rw [this] at hz1 hzR
    linarith
  have hsmall : ‖s/z‖ ≤ (1/2 : ℝ) := by
    rw [norm_div]
    apply (div_le_iff₀ hzp).mpr
    linarith
  have he : 1-s/z = (z-s)/z := by field_simp
  have h := centered_kernel_small hsmall
  rw [he, norm_div, Real.log_div (norm_ne_zero_iff.mpr hzs) (norm_ne_zero_iff.mpr hz0), norm_div] at h
  apply h.trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hzp.le

end CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux
