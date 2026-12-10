module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperExtension
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

theorem curve_correction_hasDerivAt {P : Parameters} (C : Curve P) (i j : Fin 4)
    {A : ℂ → ℂ} {z : ℂ} (him : 0 < z.im)
    (hφ : HasDerivAt (fun w => C.g i w-C.g j w-A w) (C.y i z-C.y j z) z) :
    HasDerivAt A (correction P Beta.sq i z-correction P Beta.sq j z) z := by
  have hpos : HasDerivAt (C.g i) (C.y i z+correction P Beta.sq i z) z := C.g_deriv i z him
  have hother : HasDerivAt (C.g j) (C.y j z+correction P Beta.sq j z) z := C.g_deriv j z him
  have hh := (hpos.sub hother).sub hφ
  convert hh using 1
  · funext w
    dsimp only [Pi.sub_apply]
    ring
  · ring

theorem EndpointPhases.A_hasDerivAt {P : Parameters} {C : Curve P} {k : Fin 6}
    (E : EndpointPhases C k) : ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
      HasDerivAt E.A (correction P Beta.sq (activeFirst k) z-correction P Beta.sq (activeSecond k) z) z := by
  filter_upwards [E.phase_derivative] with z hz him
  exact curve_correction_hasDerivAt C _ _ him (hz him)

theorem exp_upper_ball_of_logderivative {A R a : ℂ → ℂ} {e r : ℝ} {N c : ℂ}
    (hr : 0 < r) (hA : AnalyticAt ℂ A (e : ℂ)) (hR : AnalyticAt ℂ R (e : ℂ)) (hR0 : R e ≠ 0)
    (hcentre : Complex.exp (N*A e) = c*R e)
    (hd : ∀ z ∈ Metric.ball (e : ℂ) r ∩ {w : ℂ | 0 < w.im},
      HasDerivAt A (a z) z ∧ HasDerivAt R (N*a z*R z) z ∧ R z ≠ 0) :
    ∀ z ∈ Metric.ball (e : ℂ) r ∩ {w : ℂ | 0 < w.im}, Complex.exp (N*A z) = c*R z := by
  let S := Metric.ball (e : ℂ) r ∩ {w : ℂ | 0 < w.im}
  have hS : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hconn : IsPreconnected S :=
    ((convex_ball (e : ℂ) r).inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
  have he : (e : ℂ) ∈ closure S := by
    apply isOpen_ball.inter_closure
    refine ⟨Metric.mem_ball_self hr,?_⟩
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hqd (z : ℂ) (hz : z ∈ S) : HasDerivAt (fun w => Complex.exp (N*A w)/R w) 0 z := by
    obtain ⟨hAz,hRz,hzne⟩ := hd z hz
    have hh := ((hAz.const_mul N).cexp).div hRz hzne
    convert hh using 1 <;> ring
  have hQ : AnalyticAt ℂ (fun z => Complex.exp (N*A z)/R z) (e : ℂ) :=
    (analyticAt_const.mul hA).cexp.div hR hR0
  have hQ0 : Complex.exp (N*A e)/R e = c := (div_eq_iff hR0).mpr hcentre
  have heq := eqOn_of_deriv_eq_at_boundary hS hconn he
    (fun z hz => (hqd z hz).differentiableAt.differentiableWithinAt)
    (fun _ _ => differentiableWithinAt_const c)
    (fun z hz => (hqd z hz).deriv.trans (hasDerivAt_const z c).deriv.symm)
    hQ.continuousAt.continuousWithinAt continuousWithinAt_const hQ0
  intro z hz
  exact (div_eq_iff (hd z hz).2.2).mp (heq hz)

theorem exp_upper_germ_of_logderivative {A R a : ℂ → ℂ} {e : ℝ} {N c : ℂ}
    (hA : AnalyticAt ℂ A (e : ℂ)) (hR : AnalyticAt ℂ R (e : ℂ)) (hR0 : R e ≠ 0)
    (hcentre : Complex.exp (N*A e) = c*R e)
    (hd : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), 0 < z.im →
      HasDerivAt A (a z) z ∧ HasDerivAt R (N*a z*R z) z) :
    ∀ᶠ z : ℂ in 𝓝 (e : ℂ), 0 < z.im → Complex.exp (N*A z) = c*R z := by
  have hQ : AnalyticAt ℂ (fun z => Complex.exp (N*A z)/R z) (e : ℂ) :=
    (analyticAt_const.mul hA).cexp.div hR hR0
  have hQ0 : Complex.exp (N*A e)/R e = c := (div_eq_iff hR0).mpr hcentre
  have hne : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), R z ≠ 0 := hR.continuousAt.eventually_ne hR0
  have heq := upper_germ_unique hQ.continuousAt.continuousWithinAt
    (continuousWithinAt_const (b := c)) hQ0 (by
      filter_upwards [hd,hne] with z hz hzne
      intro him
      obtain ⟨hAz,hRz⟩ := hz him
      have hq := ((hAz.const_mul N).cexp).div hRz hzne
      have hqd : HasDerivAt (fun w => Complex.exp (N*A w)/R w) 0 z := by
        convert hq using 1 <;> ring
      exact ⟨hqd,hasDerivAt_const z c⟩)
  filter_upwards [heq,hne] with z hz hzne
  intro him
  exact (div_eq_iff hzne).mp (hz him)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd


