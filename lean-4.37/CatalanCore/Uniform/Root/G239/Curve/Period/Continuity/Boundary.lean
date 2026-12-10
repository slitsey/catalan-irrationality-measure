module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.Transport
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Fields

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

-- The boundary derivative proof is the generic PreparedCurve form of Signs/Fields.lean.
theorem real_primitive_derivative {P : Parameters} (S : PreparedCurve P) {I : Fin 9} {x : ℝ} (hx : x ∈ S.ends.interval I)
    (hm : x ≠ -1) (hzero : x ≠ 0) (hp : x ≠ 1) (k : Fin 4) :
    HasDerivAt (fun t : ℝ => S.g k t) (S.y k x + (![
      (P.g0 / P.n0 : ℝ) / Beta.sq x - (P.h0 / P.n0 : ℝ) / ((x : ℂ) - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / x,
      -((P.g0 / P.n0 : ℝ) / Beta.sq x) - (P.h0 / P.n0 : ℝ) / ((x : ℂ) - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / x,
      0, (P.b0 / P.n0 : ℝ) / (x : ℂ) + (P.q0 / P.n0 : ℝ) / ((x : ℂ) - 1)] : Fin 4 → ℂ) k) x := by
  obtain ⟨F, hF, he⟩ := (S.sheets.y_real I x hx hzero k).1
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hzero
  have hpC : (x : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hp
  have hs : Beta.sqUpper (x : ℂ) ≠ 0 := by
    apply Beta.sqUpper_ne_zero
    · exact_mod_cast hm
    · exact_mod_cast hp
  let A : ℂ → ℂ := fun z => (![
    (P.g0 / P.n0 : ℝ) / Beta.sqUpper z - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
    -((P.g0 / P.n0 : ℝ) / Beta.sqUpper z) - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
    0, (P.b0 / P.n0 : ℝ) / z + (P.q0 / P.n0 : ℝ) / (z - 1)] : Fin 4 → ℂ) k
  have ha (c : ℝ) : AnalyticAt ℂ (fun z : ℂ => (c : ℂ) / Beta.sqUpper z) (x : ℂ) :=
    analyticAt_const.mul ((Beta.analyticAt_sqUpper_real hm hp).inv hs)
  have hb (c : ℝ) : AnalyticAt ℂ (fun z : ℂ => (c : ℂ) / (z - 1)) (x : ℂ) :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hpC)
  have hc (c : ℝ) : AnalyticAt ℂ (fun z : ℂ => (c : ℂ) / z) (x : ℂ) :=
    analyticAt_const.mul (analyticAt_id.inv hxC)
  have hA : AnalyticAt ℂ A (x : ℂ) := by
    fin_cases k
    · exact ((ha _).sub (hb _)).add (hc _)
    · exact ((ha _).neg.sub (hb _)).add (hc _)
    · exact analyticAt_const
    · exact (hc _).add (hb _)
  have hd : HasDerivAt (fun t : ℝ => S.g k t) (F x + A x) x := by
    apply hasDerivAt_real_boundary (S.integrals.g_cont k) (hF.add hA)
    filter_upwards [he] with z hz hzim
    simpa [A, hz (le_of_lt hzim), Beta.sqUpper_eq_sq (le_of_lt hzim)] using S.integrals.g_deriv k z hzim
  have hFx := he.self_of_nhds (show 0 ≤ (x : ℂ).im by simp)
  simpa [A, ← hFx, Beta.sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp)] using hd

end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity

