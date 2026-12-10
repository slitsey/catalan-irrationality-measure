module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve

 theorem halfPower_negative {x : ℝ} (hx : x < 0) :
    ((x : ℂ) ^ (1/2 : ℂ)).re = 0 ∧ 0 < ((x : ℂ) ^ (1/2 : ℂ)).im := by
  have hs : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  rw [hs,Complex.cpow_ofReal_re,Complex.cpow_ofReal_im,Complex.arg_ofReal_of_neg hx]
  have he : Real.pi * (1/2 : ℝ) = Real.pi/2 := by ring
  rw [he,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one]
  exact ⟨rfl,Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hx.ne)) _⟩

 theorem halfPower_positive {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ (1/2 : ℂ)).im = 0 ∧ 0 < ((x : ℂ) ^ (1/2 : ℂ)).re := by
  have hs : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  rw [hs,Complex.cpow_ofReal_re,Complex.cpow_ofReal_im,Complex.arg_ofReal_of_nonneg hx.le]
  simp only [zero_mul,Real.cos_zero,Real.sin_zero,mul_zero,mul_one]
  exact ⟨trivial,Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hx.ne')) _⟩

#print axioms halfPower_negative
#print axioms halfPower_positive
end CatalanCore.Uniform.Root.G239.Curve
