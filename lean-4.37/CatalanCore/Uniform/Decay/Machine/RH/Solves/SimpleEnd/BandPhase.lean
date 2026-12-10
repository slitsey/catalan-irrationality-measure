module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RadialPrimitive
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.MeetingLimit

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Set Metric MeasureTheory CatalanMeasure.Parametric

theorem EndDisc.radial_phase {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) (him : 0 < z.im) :
    (∫ t : ℝ in (0 : ℝ)..1, (z-endpointCentre C k)*
      (C.y (activeFirst k) (radialPoint (endpointCentre C k) z t)-
        C.y (activeSecond k) (radialPoint (endpointCentre C k) z t))) =
      C.g (activeFirst k) z-C.g (activeSecond k) z-E.A z := by
  have hA : ContinuousOn E.A (ball (endpointCentre C k : ℂ) D.radius) :=
    fun w hw => (D.phases w hw).A_analytic.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun w => C.g (activeFirst k) w-C.g (activeSecond k) w-E.A w)
      (ball (endpointCentre C k : ℂ) D.radius ∩ {w : ℂ | 0 ≤ w.im}) := by
    simpa only [Pi.sub_def] using
      (((C.g_cont (activeFirst k)).sub (C.g_cont (activeSecond k))).mono inter_subset_right).sub
        (hA.mono inter_subset_left)
  have hd : ∀ w ∈ ball (endpointCentre C k : ℂ) D.radius ∩ {w : ℂ | 0 < w.im},
      HasDerivAt (fun v => C.g (activeFirst k) v-C.g (activeSecond k) v-E.A v)
        (C.y (activeFirst k) w-C.y (activeSecond k) w) w :=
    fun w hw => (D.phases w hw.1).phase_derivative hw.2
  have hint := simple_meeting_segment_integrable (endpointCentre_meet C k)
    (C.y_holo (activeFirst k)) (C.y_holo (activeSecond k)) him
  have he := radial_integral_eq hcont hd hz him hint
  have h0 : C.g (activeFirst k) (endpointCentre C k)-C.g (activeSecond k) (endpointCentre C k)-
      E.A (endpointCentre C k) = 0 := by rw [E.A_centre]; ring
  simpa only [h0,sub_zero] using he

theorem EndDisc.band_phase {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) (him : 0 < z.im) :
    bandPhase C (activeSecond k) (activeFirst k) (endpointCentre C k) z =
      -(C.g (activeFirst k) z-C.g (activeSecond k) z-E.A z).re := by
  have he : (fun t : ℝ => (z-endpointCentre C k)*
      (C.y (activeSecond k) (radialPoint (endpointCentre C k) z t)-
        C.y (activeFirst k) (radialPoint (endpointCentre C k) z t))) =
      fun t => -((z-endpointCentre C k)*
        (C.y (activeFirst k) (radialPoint (endpointCentre C k) z t)-
          C.y (activeSecond k) (radialPoint (endpointCentre C k) z t))) := by
    funext t
    ring
  change (∫ t : ℝ in (0 : ℝ)..1, (z-endpointCentre C k)*
    (C.y (activeSecond k) (radialPoint (endpointCentre C k) z t)-
      C.y (activeFirst k) (radialPoint (endpointCentre C k) z t))).re = _
  rw [he,intervalIntegral.integral_neg,D.radial_phase hz him,Complex.neg_re]

theorem EndDisc.airy_real_band_phase {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) (him : 0 < z.im) :
    (AiryProof.phase (E.f z)).re = -(P.n0 : ℝ)/2 *
      bandPhase C (activeSecond k) (activeFirst k) (endpointCentre C k) z := by
  rw [(D.phases z hz).phase_eq him]
  have hc : (P.n0 : ℂ)/2 = (((P.n0 : ℝ)/2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,D.band_phase hz him]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

