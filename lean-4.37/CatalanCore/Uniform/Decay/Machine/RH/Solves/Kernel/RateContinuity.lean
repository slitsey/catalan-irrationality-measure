module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Rates
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Harmonic

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology CatalanMeasure.Parametric

theorem continuous_reflected_g {P : Parameters} (C : Curve P) (a : Fin 4) :
    Continuous (fun z => (C.g a (upperProjection z)).re) := by
  apply Complex.continuous_re.comp
  exact continuousOn_univ.mp ((C.g_cont a).comp continuous_upperProjection.continuousOn
    (fun z _ => upperProjection_mem z))

/-- The reflected root modulus is continuous even at the two square-root endpoints. -/
theorem continuous_reflected_log_z₂ :
    Continuous (fun z => Real.log ‖Beta.z₂ (upperProjection z)‖) := by
  have hc : ContinuousOn (fun z : ℂ => Real.log ‖z + Beta.sqUpper z‖) upperDomain := by
    intro z hz
    exact ((continuousAt_id.add (Beta.continuousAt_sqUpper hz)).norm.log
      (norm_ne_zero_iff.mpr (Beta.add_sqUpper_ne_zero z))).continuousWithinAt
  have hcomp := continuousOn_univ.mp (hc.comp continuous_upperProjection.continuousOn
    (fun z _ => upperProjection_mem z))
  convert hcomp using 1
  funext z
  simp only [Function.comp_apply, Beta.z₂, Beta.sqUpper_eq_sq (upperProjection_mem z)]

theorem continuous_columnRate {P : Parameters} (C : Curve P) : Continuous (columnRate C) := by
  exact continuous_const.mul
    (((continuous_reflected_g C 0).sub (continuous_const.mul continuous_reflected_log_z₂)).max
      ((continuous_reflected_g C 1).add (continuous_const.mul continuous_reflected_log_z₂)))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

