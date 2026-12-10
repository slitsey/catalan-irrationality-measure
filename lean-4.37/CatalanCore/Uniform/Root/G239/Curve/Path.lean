module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-- One cubic path from the positive to the negative real crossing through
the complex node. The coefficients depend only on that node. -/
noncomputable def cubicPath (w : ℂ) (s : ℝ) : ℂ :=
  ((1 / 2 - s / 4 - 9 / 5 * s ^ 2 + 3 / 5 * s ^ 3 : ℝ) : ℂ) +
    ((4 * s * (1 - s) : ℝ) : ℂ) * w +
    ((s * (1 - s) * (11 / 5 - 22 / 5 * s) : ℝ) : ℂ) * Complex.I

theorem cubicPath_continuous (w : ℂ) : Continuous (cubicPath w) := by
  unfold cubicPath
  fun_prop

theorem cubicPath_zero (w : ℂ) : cubicPath w 0 = 1 / 2 := by
  norm_num [cubicPath]

theorem cubicPath_one (w : ℂ) : cubicPath w 1 = -19 / 20 := by
  norm_num [cubicPath]

theorem cubicPath_half (w : ℂ) : cubicPath w (1 / 2) = w := by
  norm_num [cubicPath]

theorem cubicPath_im (w : ℂ) (s : ℝ) :
    (cubicPath w s).im = s * (1 - s) * (4 * w.im + 11 / 5 - 22 / 5 * s) := by
  simp only [cubicPath, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one]
  ring

/-- A single linear bound on the node proves the half-plane condition on
the entire open parameter interval. -/
theorem cubicPath_im_pos (w : ℂ) (hw : 11 / 20 < w.im)
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < (cubicPath w s).im := by
  rw [cubicPath_im]
  have hfactor : 0 < 4 * w.im + 11 / 5 - 22 / 5 * s := by
    have := hs.2
    linarith
  exact mul_pos (mul_pos hs.1 (sub_pos.mpr hs.2)) hfactor

#print axioms cubicPath_continuous
#print axioms cubicPath_zero
#print axioms cubicPath_one
#print axioms cubicPath_half
#print axioms cubicPath_im
#print axioms cubicPath_im_pos

end CatalanCore.Uniform.Root.G239.Curve
