module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Facts
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class Set
open scoped BigOperators
export CatalanCore.Uniform.Decay.Machine.Lowner.Grouped (helper_floor helperCoordinate_ne_int helperPoint_ne_nat helperCoordinate_injective)
theorem real_cone_gap {x y B : ℝ} {z : ℂ} (hB : 0 ≤ B)
    (hy : 1 ≤ |y - x|) (hz : |z.re - x| ≤ B * |z.im|) :
    1 / (B + 1) ≤ ‖(y : ℂ) - z‖ := by
  have hr : |y - z.re| ≤ ‖(y : ℂ) - z‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((y : ℂ) - z)
  have hi : |z.im| ≤ ‖(y : ℂ) - z‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((y : ℂ) - z)
  have ht : |y - x| ≤ |y - z.re| + |z.re - x| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (y - z.re) (z.re - x)
  apply (div_le_iff₀ (by linarith : 0 < B + 1)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hi hB]

end CatalanCore.Uniform.Decay.Machine.Lowner
