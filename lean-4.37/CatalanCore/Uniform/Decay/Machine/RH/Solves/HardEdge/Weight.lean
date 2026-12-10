module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.WeightDefs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

theorem rowCoefficient_analyticAt (p : Beta.Tuple) {H R : ℂ → ℂ}
    (hH : AnalyticAt ℂ H (-1)) (hR : AnalyticAt ℂ R (-1)) (hR0 : R (-1) ≠ 0) :
    AnalyticAt ℂ (rowCoefficient p H R) (-1) := by
  have hbase : AnalyticAt ℂ (fun z : ℂ => 1 - 1 / z) (-1) :=
    analyticAt_const.fun_sub (analyticAt_const.fun_div analyticAt_id (by norm_num))
  have hpow : AnalyticAt ℂ (fun z : ℂ => (1 - 1 / z) ^ p.h) (-1) :=
    hbase.fun_zpow (by norm_num)
  have hzpow : AnalyticAt ℂ (fun z : ℂ => z ^ (-p.C)) (-1) :=
    analyticAt_id.fun_zpow (by norm_num)
  have hN : AnalyticAt ℂ (fun z : ℂ =>
      -(Real.pi * Complex.I) * (1 - 1 / z) ^ p.h * z ^ (-p.C) * H z) (-1) :=
    ((analyticAt_const.fun_mul hpow).fun_mul hzpow).fun_mul hH
  have hD : AnalyticAt ℂ (fun z : ℂ => 8 * R z) (-1) := analyticAt_const.fun_mul hR
  exact hN.fun_div hD (mul_ne_zero (by norm_num) hR0)
theorem rowCoefficient_ne (p : Beta.Tuple) {H R : ℂ → ℂ}
    (hH : H (-1) ≠ 0) (hR : R (-1) ≠ 0) : rowCoefficient p H R (-1) ≠ 0 := by
  simp [rowCoefficient, hH, hR, Real.pi_ne_zero, _root_.zpow_ne_zero]

/-- The analytic coefficient gives the exact raw left-row jump, with no limiting constant derived. -/
theorem rowCoefficient_matches (p : Beta.Tuple) (H R : ℂ → ℂ) {z w t : ℂ}
    (hw : w ≠ 0) (hR : R z ≠ 0) (hs : Beta.sq z ≠ 0)
    (hrel : w * R z = Beta.sq z * H z / 4) :
    2 * rowCoefficient p H R z / (w * Beta.z₂ z ^ p.g) = rawRowWeight p t false z := by
  have hH : H z = 4 * w * R z / Beta.sq z := by
    apply (eq_div_iff hs).mpr
    linear_combination -4 * hrel
  rw [rowCoefficient, hH, rawRowWeight]
  simp only [Bool.false_eq_true, ite_false, _root_.zpow_neg]
  field_simp [hw, hR, hs, _root_.zpow_ne_zero _ (Solves.z₂_ne_zero z)]
  <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge




