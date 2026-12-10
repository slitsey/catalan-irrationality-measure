module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Defs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Complex
open CatalanCore.Uniform.Decay.Machine.RH

theorem reference_log_norm_I (a : ℝ) : 2*Real.log ‖(a:ℂ)+Complex.I‖=Real.log (a^2+1) := by
  have hh : ‖(a:ℂ)+Complex.I‖^2=a^2+1 := by
    rw [←Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply,pow_two]
  have h:=congrArg Real.log hh
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

theorem reference_log_minus_two_I : Real.log ‖((-2:ℝ):ℂ)+Complex.I‖=(1/2:ℝ)*Real.log 5 := by
  have h:=reference_log_norm_I (-2)
  norm_num at h ⊢
  linarith

theorem reference_log_half : Real.log (1/2:ℝ)= -Real.log 2 := by
  rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one]
  ring

theorem reference_log_half_I : Real.log ‖((1/2:ℝ):ℂ)+Complex.I‖=(1/2:ℝ)*Real.log 5-Real.log 2 := by
  have h:=reference_log_norm_I (1/2)
  have he : (1/2:ℝ)^2+1=5/(2:ℝ)^2 := by norm_num
  rw [he,Real.log_div (by norm_num : (5:ℝ)≠0) (by norm_num : (2:ℝ)^2≠0),Real.log_pow] at h
  linarith

theorem reference_log_one_I : Real.log ‖((1:ℝ):ℂ)+Complex.I‖=(1/2:ℝ)*Real.log 2 := by
  have h:=reference_log_norm_I 1
  norm_num at h ⊢
  linarith

theorem reference_log_zero_I : Real.log ‖((0:ℝ):ℂ)+Complex.I‖=0 := by simp

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


