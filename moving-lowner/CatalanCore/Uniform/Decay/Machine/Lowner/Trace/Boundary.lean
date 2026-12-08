module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Analytic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Set Filter Topology

theorem ratio_ofReal (ξ η x u : ℝ) : ratio ξ η x (u : ℂ) =
    (((u - Primitive.w ξ η x) / (u + (Primitive.w ξ η x)⁻¹) : ℝ) : ℂ) := by
  simp [ratio, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add]

/-- The principal logarithm extends from above at a nonzero real ratio,
including a negative one, whose upper boundary argument is pi. -/
theorem log_ratio_continuousWithinAt (ξ η x u : ℝ) (hη : 0 < η)
    (hn : u ≠ Primitive.w ξ η x) (hd : u ≠ -(Primitive.w ξ η x)⁻¹) :
    ContinuousWithinAt (fun v => Complex.log (ratio ξ η x v)) CoverAux.upper (u : ℂ) := by
  have hden : u + (Primitive.w ξ η x)⁻¹ ≠ 0 :=
    fun h => hd (eq_neg_of_add_eq_zero_left h)
  have hnum : u - Primitive.w ξ η x ≠ 0 := sub_ne_zero.mpr hn
  have hval : (u - Primitive.w ξ η x) / (u + (Primitive.w ξ η x)⁻¹) ≠ 0 :=
    div_ne_zero hnum hden
  have hdc : (u : ℂ) + (Primitive.w ξ η x : ℂ)⁻¹ ≠ 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_inv] using Complex.ofReal_ne_zero.mpr hden
  have hca : AnalyticAt ℂ (ratio ξ η x) (u : ℂ) :=
    (analyticAt_id.fun_sub analyticAt_const).div (analyticAt_id.fun_add analyticAt_const) hdc
  have hc : ContinuousAt (ratio ξ η x) (u : ℂ) := hca.continuousAt
  have hl : ContinuousWithinAt Complex.log {v : ℂ | 0 ≤ v.im} (ratio ξ η x (u : ℂ)) := by
    rw [ratio_ofReal]
    change ContinuousWithinAt Complex.log _
      ((((u - Primitive.w ξ η x) / (u + (Primitive.w ξ η x)⁻¹) : ℝ) : ℂ))
    rcases lt_or_gt_of_ne hval with hneg | hpos
    · exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero (by exact hneg) (by rfl)
    · exact (continuousAt_clog (Complex.mem_slitPlane_iff.mpr
        (Or.inl (by exact hpos)))).continuousWithinAt
  exact hl.comp hc.continuousWithinAt (fun v hv => (ratio_im_pos ξ η x hη hv).le)

def RegularReal (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ) : Prop :=
  u ≠ 0 ∧ ∀ q ∈ charges, u ≠ Primitive.w ξ η q.1 ∧ u ≠ -(Primitive.w ξ η q.1)⁻¹

theorem phase_continuousWithinAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ)
    (hη : 0 < η) (hu : RegularReal ξ η charges u) :
    ContinuousWithinAt (phase ξ η charges) CoverAux.upper (u : ℂ) := by
  have hs : ContinuousWithinAt (fun v =>
      (charges.map fun q => (q.2 : ℂ) * Complex.log (ratio ξ η q.1 v)).sum)
      CoverAux.upper (u : ℂ) := by
    induction charges with
    | nil => simpa only [List.map_nil, List.sum_nil] using continuousWithinAt_const
    | cons q qs ih =>
      have hq := hu.2 q (by simp)
      have hqs : RegularReal ξ η qs u := ⟨hu.1, fun c hc => hu.2 c (by simp [hc])⟩
      simpa only [List.map_cons, List.sum_cons] using
        (continuousWithinAt_const.fun_mul (log_ratio_continuousWithinAt ξ η q.1 u hη hq.1 hq.2)).fun_add (ih hqs)
  exact continuousWithinAt_const.fun_add hs

/-- W has an upper boundary value at every real point away from its charge lifts. -/
theorem potential_continuousWithinAt_regular (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ)
    (hη : 0 < η) (hu : RegularReal ξ η charges u) :
    ContinuousWithinAt (potential ξ η charges) CoverAux.upper (u : ℂ) := by
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1
  have hza : AnalyticAt ℂ (CoverAux.projection ξ η) (u : ℂ) :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul
      (analyticAt_id.fun_sub (analyticAt_id.inv huc)))
  have hz : ContinuousWithinAt (CoverAux.projection ξ η) CoverAux.upper (u : ℂ) :=
    hza.continuousAt.continuousWithinAt
  have hs : ContinuousWithinAt (fun v =>
      (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η v - (q.1 : ℂ)) *
        Complex.log (ratio ξ η q.1 v)).sum) CoverAux.upper (u : ℂ) := by
    induction charges with
    | nil => simpa only [List.map_nil, List.sum_nil] using continuousWithinAt_const
    | cons q qs ih =>
      have hq := hu.2 q (by simp)
      have hqs : RegularReal ξ η qs u := ⟨hu.1, fun c hc => hu.2 c (by simp [hc])⟩
      simpa only [List.map_cons, List.sum_cons] using
        ((continuousWithinAt_const.fun_mul (hz.fun_sub continuousWithinAt_const)).fun_mul
          (log_ratio_continuousWithinAt ξ η q.1 u hη hq.1 hq.2)).fun_add (ih hqs)
  exact (((continuousWithinAt_const.fun_mul hz).fun_add hs).fun_add continuousWithinAt_const)

#print axioms phase_continuousWithinAt
#print axioms potential_continuousWithinAt_regular

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


