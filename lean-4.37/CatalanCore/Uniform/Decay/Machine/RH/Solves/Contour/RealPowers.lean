module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- Positive real integer powers have no phase. -/
theorem real_zpow_positive (r : ℝ) (hr : 0 < r) (k : ℤ) :
    (r : ℂ) ^ k = (‖(r : ℂ) ^ k‖ : ℂ) := by
  have he : (r : ℂ) ^ k = ((r ^ k : ℝ) : ℂ) := by norm_cast
  rw [he,Complex.norm_real,Real.norm_of_nonneg (zpow_pos hr k).le]

/-- Negative real integer powers have precisely the integer sign. -/
theorem real_zpow_negative (r : ℝ) (hr : r < 0) (k : ℤ) :
    (r : ℂ) ^ k = (-1 : ℂ) ^ k * (‖(r : ℂ) ^ k‖ : ℂ) := by
  have he : (r : ℂ) = (-1 : ℂ) * ((-r : ℝ) : ℂ) := by push_cast; ring
  have hn : ‖((-r : ℝ) : ℂ) ^ k‖ = ‖(r : ℂ) ^ k‖ := by simp [norm_zpow,Complex.norm_real]
  calc
    (r : ℂ) ^ k = (-1 : ℂ) ^ k * (((-r : ℝ) : ℂ) ^ k) := by rw [he,mul_zpow]
    _ = (-1 : ℂ) ^ k * (‖((-r : ℝ) : ℂ) ^ k‖ : ℂ) := by exact congrArg (fun z : ℂ => (-1 : ℂ)^k*z) (real_zpow_positive (-r) (neg_pos.mpr hr) k)
    _ = _ := by rw [hn]

theorem neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg,← inv_zpow]
  simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
