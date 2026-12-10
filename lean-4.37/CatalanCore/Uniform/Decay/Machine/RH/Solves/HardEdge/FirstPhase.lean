module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric CatalanMeasure.Parametric

/-- The first-lens exponent is uniformly positive on a small closed upper half-disc at the hard edge. -/
theorem first_phase_margin {P : Parameters} (hP : Admissible P) (C : Curve P) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∀ z ∈ ball (-1 : ℂ) r,
      0 ≤ z.im → c ≤ C.lensPhase z := by
  have hpos : 0 < C.lensPhase (-1) := by
    simpa using (C.signs hP).2.2.2.2.2 (-1) ⟨le_rfl, C.order.2.1⟩
  have hzc : ContinuousWithinAt Beta.z₂ {z : ℂ | 0 ≤ z.im} (-1) :=
    continuousOn_z₂_upper (-1) (by simp)
  have hzlog : ContinuousWithinAt (fun z => Real.log ‖Beta.z₂ z‖) {z : ℂ | 0 ≤ z.im} (-1) := by
    simpa only [Function.comp_def] using
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (z₂_ne_zero (-1)))).comp_continuousWithinAt
        (f := fun z : ℂ => ‖Beta.z₂ z‖) (x := (-1 : ℂ)) hzc.norm
  have hgre : ContinuousWithinAt (fun z => (C.g 1 z - C.g 0 z).re) {z : ℂ | 0 ≤ z.im} (-1) :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt
      ((C.g_cont 1 (-1) (by simp)).sub (C.g_cont 0 (-1) (by simp)))
  have hcont : ContinuousWithinAt C.lensPhase {z : ℂ | 0 ≤ z.im} (-1) := by
    change ContinuousWithinAt (fun z : ℂ => (C.g 1 z - C.g 0 z).re +
      2 * (P.g0 / P.n0 : ℝ) * Real.log ‖Beta.z₂ z‖) {z : ℂ | 0 ≤ z.im} (-1)
    have hlogscale : ContinuousWithinAt (fun z => (2 * (P.g0 / P.n0 : ℝ)) * Real.log ‖Beta.z₂ z‖)
        {z : ℂ | 0 ≤ z.im} (-1) := continuousWithinAt_const.mul hzlog
    simpa only [Pi.add_def] using hgre.add hlogscale
  have he := hcont.tendsto.eventually (lt_mem_nhds (half_lt_self hpos))
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r, hr, C.lensPhase (-1) / 2, half_pos hpos, ?_⟩
  intro z hz him
  exact (hball hz him).le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


