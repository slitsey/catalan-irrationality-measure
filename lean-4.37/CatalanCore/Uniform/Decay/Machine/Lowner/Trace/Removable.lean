module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Ratio

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Filter Topology

private theorem norm_log_le (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  calc
    ‖Complex.log z‖ ≤ ‖(Real.log ‖z‖ : ℂ)‖ + ‖(Complex.arg z : ℂ) * I‖ :=
      norm_add_le _ _
    _ = |Real.log ‖z‖| + |Complex.arg z| := by simp
    _ ≤ _ := add_le_add le_rfl (Complex.abs_arg_le_pi z)

private theorem norm_log_inv_le (z : ℂ) : ‖Complex.log z⁻¹‖ ≤ |Real.log ‖z‖| + Real.pi := by
  simpa only [norm_inv, Real.log_inv, abs_neg] using norm_log_le z⁻¹

private theorem norm_mul_log_bound (z : ℂ) :
    ‖z * Complex.log z‖ ≤ |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖ := by
  rw [norm_mul]
  calc
    _ ≤ ‖z‖ * (|Real.log ‖z‖| + Real.pi) :=
      mul_le_mul_of_nonneg_left (norm_log_le z) (norm_nonneg z)
    _ = _ := by rw [abs_mul, abs_of_nonneg (norm_nonneg z)]; ring

private theorem norm_mul_log_inv_bound (z : ℂ) :
    ‖z * Complex.log z⁻¹‖ ≤ |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖ := by
  rw [norm_mul]
  calc
    _ ≤ ‖z‖ * (|Real.log ‖z‖| + Real.pi) :=
      mul_le_mul_of_nonneg_left (norm_log_inv_le z) (norm_nonneg z)
    _ = _ := by rw [abs_mul, abs_of_nonneg (norm_nonneg z)]; ring

private theorem log_bound_tendsto :
    Tendsto (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖) :=
    ((Real.continuous_mul_log.comp continuous_norm).abs).add (continuous_const.mul continuous_norm)
  simpa using hc.tendsto (0 : ℂ)

/-- Both logarithmic charge singularities have a removable primitive at zero. -/
theorem continuousAt_mul_log_zero : ContinuousAt (fun z : ℂ => z * Complex.log z) 0 := by
  rw [ContinuousAt]
  simp only [zero_mul]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun z => norm_nonneg _) norm_mul_log_bound log_bound_tendsto

theorem continuousAt_mul_log_inv_zero : ContinuousAt (fun z : ℂ => z * Complex.log z⁻¹) 0 := by
  rw [ContinuousAt]
  simp only [zero_mul]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun z => norm_nonneg _) norm_mul_log_inv_bound log_bound_tendsto

#print axioms continuousAt_mul_log_zero
#print axioms continuousAt_mul_log_inv_zero

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

