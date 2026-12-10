module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.HalfPower

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve

 theorem inverseHalfPower_negative {x : ℝ} (hx : x < 0) :
    ((x : ℂ) ^ (-1/2 : ℂ)).re = 0 ∧ ((x : ℂ) ^ (-1/2 : ℂ)).im < 0 := by
  have hs : (-1/2 : ℂ) = ((-1/2 : ℝ) : ℂ) := by norm_num
  rw [hs,Complex.cpow_ofReal_re,Complex.cpow_ofReal_im,Complex.arg_ofReal_of_neg hx]
  have he : Real.pi * (-1/2 : ℝ) = -(Real.pi/2) := by ring
  rw [he,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_neg_one]
  exact ⟨rfl,neg_neg_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hx.ne)) _)⟩

 theorem halfPower_mul_inverseHalfPower {z : ℂ} (hz : z ≠ 0) :
    z^(1/2 : ℂ)*z^(-1/2 : ℂ)=1 := by
  rw [← Complex.cpow_add _ _ hz]
  norm_num

#print axioms inverseHalfPower_negative
end CatalanCore.Uniform.Root.G239.Curve
