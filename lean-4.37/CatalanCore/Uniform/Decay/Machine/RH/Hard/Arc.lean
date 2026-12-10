module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

/-- Lower chord estimate on an arc of length at most pi. -/
theorem chord_lower (a b : ℝ) (hab : |a - b| ≤ Real.pi) :
    2 / Real.pi * |a - b| ≤
      ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ := by
  have he : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * (a - b)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs := Real.mul_abs_le_abs_sin (x := (a - b) / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  nlinarith

end CatalanCore.Uniform.Decay.Machine.RH.Hard

