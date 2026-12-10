module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HighPath

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set

theorem highPath_norm_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖highPath s‖ ≤ 4 := by
  have hq : 0 ≤ s*(1-s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hr : -3 ≤ (highPath s).re ∧ (highPath s).re ≤ 3 := by
    rw [highPath_re]
    constructor
    · nlinarith [hs.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 6-4*s by linarith [hs.2])]
  have hi : 0 ≤ (highPath s).im ∧ (highPath s).im ≤ 2 := by
    rw [highPath_im]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (s-1/2)]
  have hr2 : (highPath s).re^2 ≤ 9 := by
    nlinarith [mul_nonneg (show 0 ≤ (highPath s).re+3 by linarith [hr.1])
      (show 0 ≤ 3-(highPath s).re by linarith [hr.2])]
  have hi2 : (highPath s).im^2 ≤ 4 := by
    nlinarith [mul_nonneg hi.1 (show 0 ≤ 2-(highPath s).im by linarith [hi.2])]
  have hn := Complex.sq_norm (highPath s)
  rw [Complex.normSq_apply] at hn
  nlinarith [norm_nonneg (highPath s)]

#print axioms highPath_norm_bound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
