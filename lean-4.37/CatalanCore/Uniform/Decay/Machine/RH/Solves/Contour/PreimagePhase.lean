module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealRoots
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealPowers
@[expose] public section
set_option autoImplicit false
open Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- The continuous upper preimage argument reconstructs its exact unit factor. -/
theorem z₂_polar (x : ℝ) :
    (‖Beta.z₂ x‖ : ℂ) * Complex.exp ((angle x : ℂ)*Complex.I) = Beta.z₂ x := by
  have he : Complex.exp ((angle x : ℂ)*Complex.I) =
      Complex.exp (((Complex.log (-Complex.I*Beta.z₂ x)).im : ℂ)*Complex.I) * Complex.I := by
    rw [angle,Complex.ofReal_add,add_mul,Complex.exp_add]
    congr 1
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  rw [he,← mul_assoc,Complex.log_im]
  have hn : ‖-Complex.I*Beta.z₂ x‖ = ‖Beta.z₂ x‖ := by simp
  rw [← hn,Complex.norm_mul_exp_arg_mul_I]
  calc
    (-Complex.I*Beta.z₂ x)*Complex.I = -(Beta.z₂ x*(Complex.I*Complex.I)) := by ring
    _ = Beta.z₂ x := by simp

/-- Integer preimage powers have exactly the continuous argument phase and their norm. -/
theorem z₂_zpow_polar (x : ℝ) (k : ℤ) :
    Beta.z₂ x ^ k = (‖Beta.z₂ x ^ k‖ : ℂ) *
      Complex.exp ((k : ℂ)*(angle x : ℂ)*Complex.I) := by
  have hp : 0 < ‖Beta.z₂ (x : ℂ)‖ := norm_pos_iff.mpr (Beta.z₂_ne_zero _)
  calc
    Beta.z₂ x ^ k = ((‖Beta.z₂ x‖ : ℂ) * Complex.exp ((angle x : ℂ)*Complex.I)) ^ k := by rw [z₂_polar]
    _ = (‖Beta.z₂ x‖ : ℂ)^k * Complex.exp ((k : ℂ)*((angle x : ℂ)*Complex.I)) := by
      rw [mul_zpow,Complex.exp_intCast_mul]
    _ = _ := by
      rw [real_zpow_positive ‖Beta.z₂ x‖ hp k]
      simp only [norm_zpow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg (Beta.z₂ (x : ℂ))),mul_assoc]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
