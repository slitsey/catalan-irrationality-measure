module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ChargeFactor
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Boundary

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Set Filter Topology

noncomputable def chargePrimitive (ξ η x : ℝ) (w : ℂ) : ℂ :=
  (CoverAux.projection ξ η w - (x : ℂ)) * Complex.log (ratio ξ η x w)

theorem chargePrimitive_continuousAt_positive (ξ η x : ℝ) (hη : 0 < η) :
    ContinuousAt (chargePrimitive ξ η x) (Primitive.w ξ η x : ℂ) := by
  let a := (Primitive.w ξ η x : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Primitive.w_positive ξ η x hη).ne'
  have hd : a + a⁻¹ ≠ 0 := by
    have hh := add_pos (Primitive.w_positive ξ η x hη) (inv_pos.mpr (Primitive.w_positive ξ η x hη))
    simpa only [Complex.ofReal_add, Complex.ofReal_inv] using Complex.ofReal_ne_zero.mpr hh.ne'
  have hr : ContinuousAt (ratio ξ η x) a :=
    ((analyticAt_id.fun_sub analyticAt_const).div (analyticAt_id.fun_add analyticAt_const) hd :
      AnalyticAt ℂ (ratio ξ η x) a).continuousAt
  have hr0 : ratio ξ η x a = 0 := by simp [ratio, a]
  have hl : ContinuousAt (fun w => ratio ξ η x w * Complex.log (ratio ξ η x w)) a :=
    continuousAt_mul_log_zero.comp_of_eq hr hr0
  have hc : ContinuousAt (fun w : ℂ => ((η / 2 : ℝ) : ℂ) * (w + a⁻¹) ^ 2 / w) a := by
    fun_prop (disch := assumption)
  have hde : ∀ᶠ w : ℂ in 𝓝 a, w + a⁻¹ ≠ 0 :=
    (continuousAt_id.fun_add continuousAt_const).eventually (eventually_ne_nhds hd)
  have heq : chargePrimitive ξ η x =ᶠ[𝓝 a]
      (fun w => (((η / 2 : ℝ) : ℂ) * (w + a⁻¹) ^ 2 / w) *
        (ratio ξ η x w * Complex.log (ratio ξ η x w))) := by
    filter_upwards [eventually_ne_nhds ha, hde] with w hw hwd
    unfold chargePrimitive
    rw [projection_ratio_factor ξ η x hη hw hwd]
    ring
  exact (continuousAt_congr heq).mpr (hc.fun_mul hl)

theorem chargePrimitive_continuousAt_negative (ξ η x : ℝ) (hη : 0 < η) :
    ContinuousAt (chargePrimitive ξ η x) (-(Primitive.w ξ η x : ℂ)⁻¹) := by
  let a := (Primitive.w ξ η x : ℂ)
  let c : ℂ := -a⁻¹
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Primitive.w_positive ξ η x hη).ne'
  have hc0 : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  have hn : c - a ≠ 0 := by
    have hh : -(Primitive.w ξ η x)⁻¹ - Primitive.w ξ η x < 0 := by
      have hp := Primitive.w_positive ξ η x hη
      have hi := inv_pos.mpr hp
      linarith
    simpa only [c, a, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_inv] using
      Complex.ofReal_ne_zero.mpr hh.ne
  have hr : ContinuousAt (inverseRatio ξ η x) c :=
    ((analyticAt_id.fun_add analyticAt_const).div (analyticAt_id.fun_sub analyticAt_const) hn :
      AnalyticAt ℂ (inverseRatio ξ η x) c).continuousAt
  have hr0 : inverseRatio ξ η x c = 0 := by simp [inverseRatio, c, a]
  have hl : ContinuousAt (fun w => inverseRatio ξ η x w * Complex.log (inverseRatio ξ η x w)⁻¹) c :=
    continuousAt_mul_log_inv_zero.comp_of_eq hr hr0
  have hc : ContinuousAt (fun w : ℂ => ((η / 2 : ℝ) : ℂ) * (w - a) ^ 2 / w) c := by
    fun_prop (disch := assumption)
  have hne : ∀ᶠ w : ℂ in 𝓝 c, w - a ≠ 0 :=
    (continuousAt_id.fun_sub continuousAt_const).eventually (eventually_ne_nhds hn)
  have heq : chargePrimitive ξ η x =ᶠ[𝓝 c]
      (fun w => (((η / 2 : ℝ) : ℂ) * (w - a) ^ 2 / w) *
        (inverseRatio ξ η x w * Complex.log (inverseRatio ξ η x w)⁻¹)) := by
    filter_upwards [eventually_ne_nhds hc0, hne] with w hw hwn
    unfold chargePrimitive
    rw [projection_inverseRatio_factor ξ η x hη hw hwn, inverseRatio_inv]
    ring
  exact (continuousAt_congr heq).mpr (hc.fun_mul hl)

theorem chargePrimitive_continuousWithinAt (ξ η x u : ℝ) (hη : 0 < η) (hu : u ≠ 0) :
    ContinuousWithinAt (chargePrimitive ξ η x) CoverAux.upper (u : ℂ) := by
  by_cases hp : u = Primitive.w ξ η x
  · subst u
    exact (chargePrimitive_continuousAt_positive ξ η x hη).continuousWithinAt
  · by_cases hn : u = -(Primitive.w ξ η x)⁻¹
    · subst u
      simpa only [Complex.ofReal_neg, Complex.ofReal_inv] using
        (chargePrimitive_continuousAt_negative ξ η x hη).continuousWithinAt (s := CoverAux.upper)
    · have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
      have hz : AnalyticAt ℂ (CoverAux.projection ξ η) (u : ℂ) :=
        analyticAt_const.fun_add (analyticAt_const.fun_mul (analyticAt_id.fun_sub (analyticAt_id.inv huc)))
      exact (hz.continuousAt.continuousWithinAt.fun_sub continuousWithinAt_const).fun_mul
        (log_ratio_continuousWithinAt ξ η x u hη hp hn)

/-- Every real charge singularity of W is removable from the upper boundary. -/
theorem potential_continuousWithinAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ)
    (hη : 0 < η) (hu : u ≠ 0) :
    ContinuousWithinAt (potential ξ η charges) CoverAux.upper (u : ℂ) := by
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hz : AnalyticAt ℂ (CoverAux.projection ξ η) (u : ℂ) :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul (analyticAt_id.fun_sub (analyticAt_id.inv huc)))
  have hs : ContinuousWithinAt (fun w => (charges.map fun q => (q.2 : ℂ) *
      (CoverAux.projection ξ η w - (q.1 : ℂ)) * Complex.log (ratio ξ η q.1 w)).sum)
      CoverAux.upper (u : ℂ) := by
    induction charges with
    | nil => simpa only [List.map_nil, List.sum_nil] using continuousWithinAt_const
    | cons q qs ih =>
      simpa only [List.map_cons, List.sum_cons, chargePrimitive, mul_assoc] using
        (continuousWithinAt_const.fun_mul (chargePrimitive_continuousWithinAt ξ η q.1 u hη hu)).fun_add ih
  exact ((continuousWithinAt_const.fun_mul hz.continuousAt.continuousWithinAt).fun_add hs).fun_add continuousWithinAt_const

#print axioms potential_continuousWithinAt

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
