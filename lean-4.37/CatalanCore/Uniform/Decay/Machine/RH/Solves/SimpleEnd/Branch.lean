module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set

theorem cpow_mul_same_half_plane {w q : ℂ} (hq : 0 < q.re)
    (hside : (0 < w.im ∧ 0 < (w * q).im) ∨ (w.im < 0 ∧ (w * q).im < 0)) (p : ℂ) :
    (w * q) ^ p = w ^ p * q ^ p := by
  have hqa : |q.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq)
  apply Complex.mul_cpow
  rcases hside with hside | hside
  · have hw : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hside.1.le
    have hp : 0 ≤ (w * q).arg := Complex.arg_nonneg_iff.mpr hside.2.le
    refine ⟨by linarith [(abs_lt.mp hqa).1, Real.pi_pos], ?_⟩
    by_contra h
    have hh := Complex.arg_mul_of_pi_lt (lt_of_not_ge h)
    linarith [Complex.arg_le_pi w, (abs_lt.mp hqa).2, Real.pi_pos]
  · have hw : w.arg < 0 := Complex.arg_neg_iff.mpr hside.1
    have hp : (w * q).arg < 0 := Complex.arg_neg_iff.mpr hside.2
    refine ⟨?_, by linarith [(abs_lt.mp hqa).2, Real.pi_pos]⟩
    by_contra h
    have hh := Complex.arg_mul_of_le_neg_pi (le_of_not_gt h)
    linarith [Complex.neg_pi_lt_arg w, (abs_lt.mp hqa).1, Real.pi_pos]

theorem principal_unit_root {u : ℂ → ℂ} {e : ℂ}
    (hu : ContinuousAt u e) (hue : u e = 1) :
    ∀ᶠ z in 𝓝 e,
      0 < (exp ((2 / 3 : ℂ) * log (u z))).re ∧
      exp ((2 / 3 : ℂ) * log (u z)) ^ (3 / 2 : ℂ) = u z := by
  have hlog : ContinuousAt (fun z => (2 / 3 : ℂ) * log (u z)) e :=
    continuousAt_const.mul ((continuousAt_clog (by rw [hue]; simp)).comp hu)
  have him : Tendsto (fun z => ((2 / 3 : ℂ) * log (u z)).im) (𝓝 e) (𝓝 0) := by
    simpa only [Function.comp_def, hue, Complex.log_one, mul_zero, Complex.zero_im] using
      (Complex.continuous_im.continuousAt.comp hlog).tendsto
  have hq := Complex.continuous_exp.continuousAt.comp hlog
  have hre : Tendsto (fun z => (exp ((2 / 3 : ℂ) * log (u z))).re) (𝓝 e) (𝓝 1) := by
    simpa only [Function.comp_def, hue, Complex.log_one, mul_zero, Complex.exp_zero, Complex.one_re] using
      (Complex.continuous_re.continuousAt.comp hq).tendsto
  have hune : ∀ᶠ z in 𝓝 e, u z ≠ 0 := hu.eventually_ne (by rw [hue]; norm_num)
  filter_upwards [him.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < (0 : ℝ)) Real.pi_pos),
    hre.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hune] with z hz hre hune
  refine ⟨hre, ?_⟩
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp hz.1 hz.2.le]
  rw [show (2 / 3 : ℂ) * log (u z) * (3 / 2 : ℂ) = log (u z) by ring,
    Complex.exp_log hune]

theorem neg_three_halves {w : ℂ} (hw : 0 < w.im) :
    (-w) ^ (3 / 2 : ℂ) = I * w ^ (3 / 2 : ℂ) := by
  have hw0 : w ≠ 0 := by intro h; simpa [h] using hw
  have hl : log (-w) = log w - (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
  have he : exp (-((Real.pi : ℂ) * I * (3 / 2 : ℂ))) = I := by
    calc exp (-((Real.pi : ℂ) * I * (3 / 2 : ℂ))) = exp ((Real.pi : ℂ) / 2 * I) := by
           apply Complex.exp_eq_exp_iff_exists_int.mpr
           refine ⟨-1, ?_⟩
           push_cast
           ring
         _ = I := Complex.exp_pi_div_two_mul_I
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hw0), hl, sub_mul, sub_eq_add_neg,
    Complex.exp_add, he, Complex.cpow_def_of_ne_zero hw0]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
