module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Reflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.PhysicalWeights

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Complex CatalanMeasure.Parametric

theorem reflected_ratio_norm (z : ℂ) :
    ‖1 - 1 / upperProjection z‖ = ‖1 - 1 / z‖ := by
  by_cases hz : 0 ≤ z.im
  · rw [upperProjection_eq_self hz]
  · have he : upperProjection z = (starRingEnd ℂ) z := by
      apply Complex.ext <;> simp [upperProjection, abs_of_neg (lt_of_not_ge hz)]
    rw [he]
    have hh : 1 - 1 / (starRingEnd ℂ) z = (starRingEnd ℂ) (1 - 1 / z) := by simp
    rw [hh]
    exact norm_star _

theorem reflected_rowWeightRate (P : Parameters) (z : ℂ) :
    rowWeightRate P (upperProjection z) = rowWeightRate P z := by
  simp only [rowWeightRate, reflected_ratio_norm, upperProjection_norm, reflected_root_norm]

theorem reflected_columnWeightRate (P : Parameters) (z : ℂ) :
    columnWeightRate P (upperProjection z) = columnWeightRate P z := by
  simp only [columnWeightRate, upperProjection_norm, upperProjection_sub_one_norm]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
