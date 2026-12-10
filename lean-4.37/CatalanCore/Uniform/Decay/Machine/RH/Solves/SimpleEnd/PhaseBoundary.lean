module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PhaseReal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

theorem phase_re_abs_arg {z : ℂ} (hz : z ≠ 0) :
    (AiryProof.phase z).re = (2/3 : ℝ)*Real.exp (Real.log ‖z‖*(3/2))*Real.cos (|z.arg| *(3/2)) := by
  rw [phase_re_eq hz]
  have he : Real.cos (|z.arg| *(3/2)) = Real.cos (z.arg*(3/2)) := by
    rw [show |z.arg| *(3/2 : ℝ) = |z.arg*(3/2)| by rw [abs_mul]; norm_num,Real.cos_abs]
  rw [he]

theorem phase_re_continuousAt {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ => (AiryProof.phase w).re) z := by
  have hne : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz
  have harg : ContinuousAt (fun w : ℂ => |w.arg|) z := by
    have hc := Real.continuous_arccos.continuousAt.comp
      (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hz))
    apply hc.congr
    filter_upwards [hne] with w hw
    exact (abs_arg_arccos hw).symm
  have hc : ContinuousAt (fun w : ℂ => (2/3 : ℝ)*Real.exp (Real.log ‖w‖*(3/2))*
      Real.cos (|w.arg| *(3/2))) z := by
    have hl := continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hz)
    exact (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (hl.mul_const (3/2)))).mul
      (Real.continuous_cos.continuousAt.comp (harg.mul_const (3/2)))
  apply hc.congr
  filter_upwards [hne] with w hw
  exact (phase_re_abs_arg hw).symm

theorem phase_re_negative_real {z : ℂ} (hz : z.re < 0) (him : z.im = 0) :
    (AiryProof.phase z).re = 0 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [phase_re_eq hz0,Complex.arg_eq_pi_iff.mpr ⟨hz,him⟩]
  have he : Real.pi*(3/2) = Real.pi+Real.pi/2 := by ring
  rw [he,Real.cos_add]
  norm_num

theorem EndDisc.band_phase_real_zero {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius)
    (hband : x ∈ C.interval (bandInterval k)) :
    (((P.n0 : ℂ)/2)*(C.g (activeFirst k) x-C.g (activeSecond k) x-E.A x)).re = 0 := by
  let S := ball (endpointCentre C k : ℂ) B.radius ∩ {z : ℂ | 0 < z.im}
  have hxcl : (x : ℂ) ∈ closure S := by
    apply isOpen_ball.inter_closure
    refine ⟨hx,?_⟩
    rw [Complex.closure_setOfPred_lt_im]
    simp
  haveI : NeBot (𝓝[S] (x : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have hp := B.phases (x : ℂ) hx
  have hneg : (E.f x).re < 0 := by simpa only [Complex.ofReal_re] using hp.real_axes.2.1 hband
  have hfi : (E.f x).im = 0 := by simpa only [Complex.ofReal_re] using hp.real_axes.1
  have hf0 : E.f x ≠ 0 := by intro h; simp [h] at hneg
  have hleft := (phase_re_continuousAt hf0).comp hp.f_analytic.continuousAt
  have hg := ((C.g_cont (activeFirst k) (x : ℂ) (by simp)).sub
    (C.g_cont (activeSecond k) (x : ℂ) (by simp))).sub hp.A_analytic.continuousAt.continuousWithinAt
  have hQc : ContinuousWithinAt (fun z : ℂ => ((P.n0 : ℂ)/2)*(C.g (activeFirst k) z-C.g (activeSecond k) z-E.A z))
      {z : ℂ | 0 ≤ z.im} (x : ℂ) := continuousWithinAt_const.mul hg
  have hright := Complex.continuous_re.continuousAt.comp_continuousWithinAt hQc
  have hsub : S ⊆ {z : ℂ | 0 ≤ z.im} := fun _ hz => show 0 ≤ _ from hz.2.le
  have heq : (fun z : ℂ => (AiryProof.phase (E.f z)).re) =ᶠ[𝓝[S] (x : ℂ)]
      (fun z => (((P.n0 : ℂ)/2)*(C.g (activeFirst k) z-C.g (activeSecond k) z-E.A z)).re) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg Complex.re ((B.phases z hz.1).phase_eq hz.2)
  have he := tendsto_nhds_unique hleft.continuousWithinAt.tendsto
    ((hright.mono hsub).tendsto.congr' heq.symm)
  dsimp only [Function.comp_apply] at he
  rw [phase_re_negative_real hneg hfi] at he
  exact he.symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
