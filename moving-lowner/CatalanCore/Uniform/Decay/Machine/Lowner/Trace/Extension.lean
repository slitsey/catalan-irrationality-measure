module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Boundary

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Set Filter Topology

noncomputable def extendLog (f : ℂ → ℂ) (c w : ℂ) : ℂ :=
  Complex.log (f w / f c) + Complex.log (f c)

/-- Normalize a local logarithm at its nonzero boundary value. -/
theorem extendLog_spec {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (hfc : f c ≠ 0)
    (hn : ∀ w ∈ CoverAux.upper, f w ≠ 0)
    (hl : ContinuousWithinAt (fun w => Complex.log (f w)) CoverAux.upper c) :
    AnalyticAt ℂ (extendLog f c) c ∧ extendLog f c c = Complex.log (f c) ∧
      extendLog f c =ᶠ[𝓝[CoverAux.upper] c] (fun w => Complex.log (f w)) := by
  have hratio : AnalyticAt ℂ (fun w => f w / f c) c := hf.div analyticAt_const hfc
  have hslit : f c / f c ∈ Complex.slitPlane := by simp [hfc]
  refine ⟨(hratio.clog hslit).fun_add analyticAt_const, by simp [extendLog, hfc], ?_⟩
  have hdiff : ContinuousWithinAt (fun w => Complex.log (f w) - Complex.log (f c)) CoverAux.upper c :=
    hl.fun_sub continuousWithinAt_const
  have him := Complex.continuous_im.continuousAt.comp_continuousWithinAt hdiff
  have hlim : Tendsto (fun w => (Complex.log (f w) - Complex.log (f c)).im)
      (𝓝[CoverAux.upper] c) (𝓝 0) := by simpa only [Function.comp_def, sub_self, Complex.zero_im] using him.tendsto
  have hbound := hlim.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [self_mem_nhdsWithin, hbound] with w hw hb
  have he : Complex.exp (Complex.log (f w) - Complex.log (f c)) = f w / f c := by
    rw [Complex.exp_sub, Complex.exp_log (hn w hw), Complex.exp_log hfc]
  unfold extendLog
  rw [← he, Complex.log_exp hb.1 hb.2.le]
  ring

noncomputable def logExtension (ξ η x u : ℝ) : ℂ → ℂ := extendLog (ratio ξ η x) (u : ℂ)

theorem logExtension_spec (ξ η x u : ℝ) (hη : 0 < η)
    (hn : u ≠ Primitive.w ξ η x) (hd : u ≠ -(Primitive.w ξ η x)⁻¹) :
    AnalyticAt ℂ (logExtension ξ η x u) (u : ℂ) ∧
      logExtension ξ η x u (u : ℂ) = Complex.log (ratio ξ η x (u : ℂ)) ∧
      logExtension ξ η x u =ᶠ[𝓝[CoverAux.upper] (u : ℂ)]
        (fun w => Complex.log (ratio ξ η x w)) := by
  have hden : u + (Primitive.w ξ η x)⁻¹ ≠ 0 :=
    fun h => hd (eq_neg_of_add_eq_zero_left h)
  have hdc : (u : ℂ) + (Primitive.w ξ η x : ℂ)⁻¹ ≠ 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_inv] using Complex.ofReal_ne_zero.mpr hden
  have ha : AnalyticAt ℂ (ratio ξ η x) (u : ℂ) :=
    (analyticAt_id.fun_sub analyticAt_const).div (analyticAt_id.fun_add analyticAt_const) hdc
  apply extendLog_spec ha
  · rw [ratio_ofReal]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hn) hden)
  · intro w hw
    exact ne_of_gt (ratio_im_pos ξ η x hη hw) ∘ congrArg Complex.im
  · exact log_ratio_continuousWithinAt ξ η x u hη hn hd

noncomputable def potentialExtension (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ) * I * CoverAux.projection ξ η w +
    (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η w - (q.1 : ℂ)) *
      logExtension ξ η q.1 u w).sum + constant ξ η charges

/-- The full potential has a local holomorphic extension at every regular real lift. -/
theorem potentialExtension_spec (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ)
    (hη : 0 < η) (hu : RegularReal ξ η charges u) :
    AnalyticAt ℂ (potentialExtension ξ η charges u) (u : ℂ) ∧
      potentialExtension ξ η charges u (u : ℂ) = potential ξ η charges (u : ℂ) ∧
      potentialExtension ξ η charges u =ᶠ[𝓝[CoverAux.upper] (u : ℂ)] potential ξ η charges := by
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1
  have hz : AnalyticAt ℂ (CoverAux.projection ξ η) (u : ℂ) :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul (analyticAt_id.fun_sub (analyticAt_id.inv huc)))
  have hs : AnalyticAt ℂ (fun w => (charges.map fun q => (q.2 : ℂ) *
      (CoverAux.projection ξ η w - (q.1 : ℂ)) * logExtension ξ η q.1 u w).sum) (u : ℂ) ∧
      (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η (u : ℂ) - (q.1 : ℂ)) *
        logExtension ξ η q.1 u (u : ℂ)).sum =
      (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η (u : ℂ) - (q.1 : ℂ)) *
        Complex.log (ratio ξ η q.1 (u : ℂ))).sum ∧
      (fun w => (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η w - (q.1 : ℂ)) *
        logExtension ξ η q.1 u w).sum) =ᶠ[𝓝[CoverAux.upper] (u : ℂ)]
      (fun w => (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η w - (q.1 : ℂ)) *
        Complex.log (ratio ξ η q.1 w)).sum) := by
    induction charges with
    | nil => exact ⟨by simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) (u : ℂ)), rfl, Filter.EventuallyEq.rfl⟩
    | cons q qs ih =>
      have hq := hu.2 q (by simp)
      have hqs : RegularReal ξ η qs u := ⟨hu.1, fun c hc => hu.2 c (by simp [hc])⟩
      obtain ⟨hqa, hqv, hqe⟩ := logExtension_spec ξ η q.1 u hη hq.1 hq.2
      obtain ⟨hsa, hsv, hse⟩ := ih hqs
      refine ⟨?_, ?_, ?_⟩
      · simpa only [List.map_cons, List.sum_cons] using
          ((analyticAt_const.fun_mul (hz.fun_sub analyticAt_const)).fun_mul hqa).fun_add hsa
      · simp only [List.map_cons, List.sum_cons, hqv, hsv]
      · filter_upwards [hqe, hse] with w hwq hws
        simp only [List.map_cons, List.sum_cons, hwq, hws]
  refine ⟨((analyticAt_const.fun_mul hz).fun_add hs.1).fun_add analyticAt_const, ?_, ?_⟩
  · unfold potentialExtension potential
    rw [hs.2.1]
  · filter_upwards [hs.2.2] with w hw
    unfold potentialExtension potential
    rw [hw]

#print axioms potentialExtension_spec

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


