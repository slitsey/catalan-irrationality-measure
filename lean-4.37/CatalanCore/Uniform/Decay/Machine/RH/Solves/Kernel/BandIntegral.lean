module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.BandContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.SoftIntegrability
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.RealPrimitive
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.UpperSegment
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric

theorem segment_hasDerivAt (e : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (e : ℂ) + r * (z - e)) (z - e) s := by
  have hh : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
  simpa using (hh.mul_const (z - e)).const_add (e : ℂ)

/-- The row opening phase is the real primitive difference, for either soft row endpoint. -/
theorem row_band_integral {P : Parameters} (hP : Admissible P) (C : Curve P) {e : ℝ} {z : ℂ}
    (hz : 0 < z.im) (he0 : e ≠ 0) (he1 : e ≠ 1) (hem : e ≠ -1)
    (hmeet : MeetAt (1 / 2) e (C.y 0) (C.y 2)) :
    bandPhase C 0 2 e z = upperRowPhase C z - upperRowPhase C e := by
  have hc := continuousOn_upper_segment hz he0 he1 hem
    (fun w hw hw0 hw1 hwm => upperRowPhase_continuousWithin C hw hw0 hw1 hwm)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => upperRowPhase C ((e : ℂ) + r * (z - e)))
        ((z - e) * (C.y 0 ((e : ℂ) + s * (z - e)) - C.y 2 ((e : ℂ) + s * (z - e)))).re s := by
    intro s hs
    apply upperRowPhase_derivative hP C (segment_hasDerivAt e z s)
    simpa [Complex.mul_im] using mul_pos hs.1 hz
  exact real_primitive_segment (F := upperRowPhase C) (H := fun w => C.y 0 w - C.y 2 w) e z hc hd
    (soft_difference_intervalIntegrable hz hmeet (C.y_holo 0) (C.y_holo 2))

/-- The column opening phase is the real primitive difference at a soft column endpoint. -/
theorem column_band_integral {P : Parameters} (C : Curve P) {e : ℝ} {z : ℂ}
    (hz : 0 < z.im) (he0 : e ≠ 0) (he1 : e ≠ 1) (hem : e ≠ -1)
    (hmeet : MeetAt (1 / 2) e (C.y 2) (C.y 3)) :
    bandPhase C 2 3 e z = upperColumnPhase C z - upperColumnPhase C e := by
  have hc := continuousOn_upper_segment hz he0 he1 hem
    (fun w hw hw0 hw1 _ => upperColumnPhase_continuousWithin C hw hw0 hw1)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => upperColumnPhase C ((e : ℂ) + r * (z - e)))
        ((z - e) * (C.y 2 ((e : ℂ) + s * (z - e)) - C.y 3 ((e : ℂ) + s * (z - e)))).re s := by
    intro s hs
    apply upperColumnPhase_derivative C (segment_hasDerivAt e z s)
    simpa [Complex.mul_im] using mul_pos hs.1 hz
  exact real_primitive_segment (F := upperColumnPhase C) (H := fun w => C.y 2 w - C.y 3 w) e z hc hd
    (soft_difference_intervalIntegrable hz hmeet (C.y_holo 2) (C.y_holo 3))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

