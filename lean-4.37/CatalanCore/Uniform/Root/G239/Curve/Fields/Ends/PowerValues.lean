module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PowerGerm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.HalfPower

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology

theorem sqrt_norm (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  have hh := congrArg norm (sqrt_squared z)
  rw [norm_pow] at hh
  have hs := Real.sq_sqrt (norm_nonneg z)
  nlinarith [norm_nonneg (Complex.sqrt z), Real.sqrt_nonneg ‖z‖]

theorem sqrt_star_real {x : ℝ} (hx : x ≠ 0) :
    star (Complex.sqrt (x : ℂ)) = if x < 0 then -Complex.sqrt (x : ℂ) else Complex.sqrt (x : ℂ) := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [if_pos hx]
    have he : (Complex.sqrt (x : ℂ)).re = 0 := by
      simpa only [Complex.sqrt, one_div] using (halfPower_negative hx).1
    apply Complex.ext <;> simp [Complex.star_def, he]
  · rw [if_neg (not_lt.mpr hx.le)]
    have he : (Complex.sqrt (x : ℂ)).im = 0 := by
      simpa only [Complex.sqrt, one_div] using (halfPower_positive hx).1
    apply Complex.ext <;> simp [Complex.star_def, he]

theorem shifted_sqrt_star {x e : ℝ} (hx : x ≠ e) :
    star (Complex.sqrt ((x : ℂ) - e)) =
      if x < e then -Complex.sqrt ((x : ℂ) - e) else Complex.sqrt ((x : ℂ) - e) := by
  rw [← Complex.ofReal_sub]
  simpa only [sub_lt_zero] using sqrt_star_real (sub_ne_zero.mpr hx)

theorem sub_div_sqrt_norm (z : ℂ) : ‖z / Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_div, sqrt_norm]
    have hs := Real.sq_sqrt (norm_nonneg z)
    have hp : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
    apply (div_eq_iff hp.ne').mpr
    nlinarith

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
