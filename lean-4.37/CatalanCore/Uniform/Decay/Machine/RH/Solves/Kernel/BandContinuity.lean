module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.BandDerivatives
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Height

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology CatalanMeasure.Parametric

theorem upperColumnPhase_continuousWithin {P : Parameters} (C : Curve P) {z : ℂ}
    (hz : 0 ≤ z.im) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContinuousWithinAt (upperColumnPhase C) upperDomain z := by
  have hg := Complex.continuous_re.continuousAt.comp_continuousWithinAt
    ((C.g_cont 2 z hz).sub (C.g_cont 3 z hz))
  have hl0 : ContinuousWithinAt (fun w : ℂ => Real.log ‖w‖) upperDomain z :=
    continuousWithinAt_id.norm.log (norm_ne_zero_iff.mpr h0)
  have hl1 : ContinuousWithinAt (fun w : ℂ => Real.log ‖1 - w‖) upperDomain z :=
    (continuousWithinAt_const.sub continuousWithinAt_id).norm.log
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h1)))
  exact (hg.add (hl0.const_mul _)).add (hl1.const_mul _)

theorem upperRowPhase_continuousWithin {P : Parameters} (C : Curve P) {z : ℂ}
    (hz : 0 ≤ z.im) (h0 : z ≠ 0) (h1 : z ≠ 1) (hm : z ≠ -1) :
    ContinuousWithinAt (upperRowPhase C) upperDomain z := by
  have hg := Complex.continuous_re.continuousAt.comp_continuousWithinAt
    ((C.g_cont 0 z hz).sub (C.g_cont 2 z hz))
  have hlz := (z₂_continuousWithin_upper z h1 hm).norm.log
    (norm_ne_zero_iff.mpr (Beta.z₂_ne_zero z))
  have hl0 : ContinuousWithinAt (fun w : ℂ => Real.log ‖w‖) upperDomain z :=
    continuousWithinAt_id.norm.log (norm_ne_zero_iff.mpr h0)
  have hphi : 1 - 1 / z ≠ 0 := by
    intro hh
    apply h1
    field_simp [h0] at hh
    linear_combination hh
  have hlphi : ContinuousWithinAt (fun w : ℂ => Real.log ‖1 - 1 / w‖) upperDomain z :=
    (continuousWithinAt_const.sub (continuousWithinAt_const.div continuousWithinAt_id h0)).norm.log
      (norm_ne_zero_iff.mpr hphi)
  exact ((hg.sub (hlz.const_mul _)).add (hlphi.const_mul _)).sub (hl0.const_mul _)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

