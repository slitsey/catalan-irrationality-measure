module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Projection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology CatalanMeasure.Parametric

noncomputable def rowRate {P : Parameters} (C : Curve P) (z : ℂ) : ℝ :=
  -(P.n0 : ℝ) * (C.g 3 (upperProjection z)).re

noncomputable def columnRate {P : Parameters} (C : Curve P) (z : ℂ) : ℝ :=
  (P.n0 : ℝ) * max
    ((C.g 0 (upperProjection z)).re - P.g0 / P.n0 * Real.log ‖Beta.z₂ (upperProjection z)‖)
    ((C.g 1 (upperProjection z)).re + P.g0 / P.n0 * Real.log ‖Beta.z₂ (upperProjection z)‖)

noncomputable def densityRate {P : Parameters} (z : ℂ) : ℝ :=
  ((P.h0 : ℝ) + P.q0) * Real.log ‖1 - z‖ -
    ((P.n0 : ℝ) + P.q0 + P.g0 + P.h0) * Real.log ‖z‖

theorem phase_real_reflection {P : Parameters} (C : Curve P) (a : Fin 4) (z : ℂ) :
    (phase C a z).re = (C.g a (upperProjection z)).re := by
  by_cases hz : 0 ≤ z.im
  · simp [phase, hz, upperProjection_eq_self hz]
  · have he : upperProjection z = star z := by
      apply Complex.ext <;> simp [upperProjection, abs_of_neg (lt_of_not_ge hz)]
    simp [phase, hz, he]

theorem continuous_rowRate {P : Parameters} (C : Curve P) : Continuous (rowRate C) := by
  have hg : Continuous (fun z => C.g 3 (upperProjection z)) :=
    continuousOn_univ.mp ((C.g_cont 3).comp continuous_upperProjection.continuousOn
      (fun z _ => upperProjection_mem z))
  exact continuous_const.mul (Complex.continuous_re.comp hg)

theorem upperProjection_norm (z : ℂ) : ‖upperProjection z‖ = ‖z‖ := by
  by_cases hz : 0 ≤ z.im
  · rw [upperProjection_eq_self hz]
  · have he : upperProjection z = star z := by
      apply Complex.ext <;> simp [upperProjection, abs_of_neg (lt_of_not_ge hz)]
    rw [he, norm_star]

theorem upperProjection_sub_one_norm (z : ℂ) : ‖1 - upperProjection z‖ = ‖1 - z‖ := by
  by_cases hz : 0 ≤ z.im
  · rw [upperProjection_eq_self hz]
  · have he : upperProjection z = star z := by
      apply Complex.ext <;> simp [upperProjection, abs_of_neg (lt_of_not_ge hz)]
    rw [he]
    simpa only [star_sub, star_one] using norm_star (1 - z)

theorem height_eq_rates {P : Parameters} (C : Curve P) (z : ℂ) :
    C.height (upperProjection z) = rowRate C z + columnRate C z + densityRate (P := P) z := by
  unfold Curve.height rowRate columnRate densityRate
  rw [upperProjection_norm, upperProjection_sub_one_norm]
  ring

/-- The diagonal exponential is exactly the height exponential. -/
theorem diagonal_exponential {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) :
    Real.exp (rowRate C z * j) * Real.exp (columnRate C z * j) *
      Real.exp (densityRate (P := P) z * j) = Real.exp (C.height (upperProjection z) * j) := by
  rw [← Real.exp_add, ← Real.exp_add, height_eq_rates]
  congr 1
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof


