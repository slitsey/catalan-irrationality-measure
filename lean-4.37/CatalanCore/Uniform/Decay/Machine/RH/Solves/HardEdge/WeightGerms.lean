module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.WeightDefs

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

/-- The row coefficient is analytic at every ordinary contour point away from zero and one. -/
theorem rowCoefficient_germ (p : Beta.Tuple) {H R : ℂ → ℂ} {x : ℂ}
    (hH : AnalyticAt ℂ H x) (hR : AnalyticAt ℂ R x)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hH0 : H x ≠ 0) (hR0 : R x ≠ 0) :
    AnalyticAt ℂ (rowCoefficient p H R) x ∧ rowCoefficient p H R x ≠ 0 := by
  have hbase0 : 1 - 1 / x ≠ 0 := by
    intro he
    field_simp [hx0] at he
    apply hx1
    linear_combination he
  have hbase : AnalyticAt ℂ (fun z : ℂ => 1 - 1 / z) x :=
    analyticAt_const.fun_sub (analyticAt_const.fun_div analyticAt_id hx0)
  have hpow : AnalyticAt ℂ (fun z : ℂ => (1 - 1 / z) ^ p.h) x := hbase.fun_zpow hbase0
  have hzpow : AnalyticAt ℂ (fun z : ℂ => z ^ (-p.C)) x := analyticAt_id.fun_zpow hx0
  constructor
  · exact (((analyticAt_const.fun_mul hpow).fun_mul hzpow).fun_mul hH).fun_div
      (analyticAt_const.fun_mul hR) (mul_ne_zero (by norm_num) hR0)
  · have hb : (1 - x⁻¹) ^ p.h ≠ 0 := by
      simpa only [one_div] using (_root_.zpow_ne_zero p.h hbase0)
    simp [rowCoefficient, hH0, hR0, Real.pi_ne_zero, _root_.zpow_ne_zero, hb, hx0]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


