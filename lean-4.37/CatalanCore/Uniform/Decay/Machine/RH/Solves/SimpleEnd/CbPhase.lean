module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.BandPhase
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensPrimitive
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensReal

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric MeasureTheory CatalanMeasure.Parametric

theorem EndDisc.cb_phase_real {P : Parameters} {C : Curve P} {E : EndpointPhases C 1}
    (B : EndDisc E) : ∀ᶠ z : ℂ in 𝓝 (C.cb : ℂ), 0 < z.im →
      (AiryProof.phase (E.f z)).re = (P.n0 : ℝ)/2*C.lensPhase z := by
  obtain ⟨r,hr,hcont⟩ := C.exists_continuousOn_lensPrimitive C.cb
  have hneigh : ∀ᶠ w : ℂ in 𝓝 (C.cb : ℂ),
      w ∈ ball (C.cb : ℂ) r ∧ w ∈ ball (C.cb : ℂ) B.radius ∧
        (w+Beta.sqUpper w)/((C.cb : ℂ)+Beta.sqUpper C.cb) ∈ slitPlane := by
    filter_upwards [ball_mem_nhds (C.cb : ℂ) hr,ball_mem_nhds (C.cb : ℂ) B.radius_pos,
      Curve.eventually_lensPrimitive_log_ratio C.cb] with w hw hrB hlog
    exact ⟨hw,hrB,hlog⟩
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hneigh
  have hφ : ContinuousOn (C.lensPrimitive C.cb) (ball (C.cb : ℂ) s ∩ {w : ℂ | 0 ≤ w.im}) :=
    hcont.mono (fun w hw => ⟨(hsub hw.1).1,hw.2⟩)
  have hd : ∀ w ∈ ball (C.cb : ℂ) s ∩ {w : ℂ | 0 < w.im},
      HasDerivAt (C.lensPrimitive C.cb) (C.y 1 w-C.y 0 w) w :=
    fun w hw => C.hasDerivAt_lensPrimitive C.cb hw.2 (hsub hw.1).2.2
  have hzero : C.lensPhase (C.cb : ℂ) = 0 :=
    C.lensPhase_eq_zero_on_free C.cb ⟨le_rfl,by linarith [C.order.2.2.1]⟩
  filter_upwards [ball_mem_nhds (C.cb : ℂ) hs] with z hz him
  have hint := simple_meeting_segment_integrable (meet_reverse C.end_cb.1)
    (C.y_holo 1) (C.y_holo 0) him
  have hL := radial_integral_eq hφ hd hz him hint
  have hE := B.radial_phase (hsub hz).2.1 him
  change (∫ t : ℝ in (0 : ℝ)..1, (z-C.cb)*
      (C.y 1 (radialPoint C.cb z t)-C.y 0 (radialPoint C.cb z t))) =
      C.g 1 z-C.g 0 z-E.A z at hE
  rw [hE] at hL
  have hreal : (C.g 1 z-C.g 0 z-E.A z).re = C.lensPhase z := by
    calc
      _ = (C.lensPrimitive C.cb z-C.lensPrimitive C.cb C.cb).re := congrArg Complex.re hL
      _ = _ := by rw [Complex.sub_re,C.re_lensPrimitive C.cb him.le,
        C.re_lensPrimitive C.cb (by simp),hzero,sub_zero]
  rw [(B.phases z (hsub hz).2.1).phase_eq him]
  change (((P.n0 : ℂ)/2)*(C.g 1 z-C.g 0 z-E.A z)).re = _
  have hc : (P.n0 : ℂ)/2 = (((P.n0 : ℝ)/2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hreal]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
