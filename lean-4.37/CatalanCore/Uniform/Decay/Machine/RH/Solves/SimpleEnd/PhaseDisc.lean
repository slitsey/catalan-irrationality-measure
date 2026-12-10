module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.AxesAtEnd
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Scaling

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

structure PhasePoint {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k) (z : ℂ) : Prop where
  f_analytic : AnalyticAt ℂ E.f z
  A_analytic : AnalyticAt ℂ E.A z
  G_analytic : AnalyticAt ℂ E.G z
  H_analytic : ∀ a, AnalyticAt ℂ (E.H a) z
  f_nonzero : z ≠ (endpointCentre C k : ℂ) → E.f z ≠ 0
  f_slit : z.im ≠ 0 → E.f z ∈ Complex.slitPlane
  f_reflect : E.f (star z) = star (E.f z)
  f_side : 0 < z.im → if bandRight k then (E.f z).im < 0 else 0 < (E.f z).im
  phase_eq : 0 < z.im → AiryProof.phase (E.f z) =
    (P.n0 : ℂ)/2*(C.g (activeFirst k) z-C.g (activeSecond k) z-E.A z)
  sum_eq : 0 ≤ z.im → C.g (activeFirst k) z+C.g (activeSecond k) z = E.G z
  passive_eq : ∀ a, 0 ≤ z.im → C.g (passiveSheet k a) z = E.H a z
  real_axes : (E.f (z.re : ℂ)).im = 0 ∧
    (z.re ∈ C.interval (bandInterval k) → (E.f (z.re : ℂ)).re < 0) ∧
    (z.re ∈ C.interval (gapInterval k) → 0 < (E.f (z.re : ℂ)).re)
  singular_ne : z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1
  marked_ne : z ∉ marked C \ {(endpointCentre C k : ℂ)}
  adjacent : ∀ I : Fin 9, z.re ∈ C.interval I → I = bandInterval k ∨ I = gapInterval k
  phase_derivative : 0 < z.im →
    HasDerivAt (fun w => C.g (activeFirst k) w-C.g (activeSecond k) w-E.A w)
      (C.y (activeFirst k) z-C.y (activeSecond k) z) z

structure PhaseDisc {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k) where
  radius : ℝ
  radius_pos : 0 < radius
  point : ∀ z ∈ ball (endpointCentre C k : ℂ) radius, PhasePoint E z

set_option maxHeartbeats 600000 in
theorem phase_disc_exists {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k) :
    Nonempty (PhaseDisc E) := by
  obtain ⟨s,hs,hreg,hmark,_⟩ := simple_disc_geometry C k
  have hHana : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), ∀ a, AnalyticAt ℂ (E.H a) z := by
    rw [Filter.eventually_all]
    exact fun a => (E.H_germ a).eventually_analyticAt
  have hHmatch : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), ∀ a,
      0 ≤ z.im → C.g (passiveSheet k a) z = E.H a z := by
    rw [Filter.eventually_all]
    exact E.passive_phase
  have hnonzero : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ),
      z ≠ (endpointCentre C k : ℂ) → E.f z ≠ 0 := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using
      coordinate_nonzero_punctured E.f_germ E.f_derivative
  have hslit := reflected_nonreal_image (bandRight k) E.f_reflection E.f_orientation
  have haxes := (Complex.continuous_re.tendsto (endpointCentre C k : ℂ)).eventually (endpoint_coordinate_axes E)
  have hp : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), PhasePoint E z := by
    filter_upwards [E.f_germ.eventually_analyticAt, E.A_germ.eventually_analyticAt,
      E.G_germ.eventually_analyticAt, hHana, hnonzero, hslit, E.f_reflection,
      E.f_orientation, E.airy_phase, E.active_sum, hHmatch, haxes,
      ball_mem_nhds (endpointCentre C k : ℂ) hs, endpoint_adjacent_eventually C k, E.phase_derivative]
      with z hf hA hG hH hfn hfs hfr hfo hfp hgs hps hax hzs hadj hfd
    have hzr : z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1 := by
      refine ⟨?_,?_,?_⟩
      · intro he; exact hreg.1 (he ▸ hzs)
      · intro he; exact hreg.2.1 (he ▸ hzs)
      · intro he; exact hreg.2.2 (he ▸ hzs)
    have hzm : z ∉ marked C \ {(endpointCentre C k : ℂ)} := by
      intro hm
      exact hm.2 (hmark z hm.1 hzs)
    exact ⟨hf,hA,hG,hH,hfn,hfs,hfr,hfo,hfp,hgs,hps,hax,hzr,hzm,hadj,hfd⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hp
  exact ⟨⟨r,hr,fun z hz => hsub hz⟩⟩

theorem PhaseDisc.star_mem {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : PhaseDisc E) {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) :
    star z ∈ ball (endpointCentre C k : ℂ) D.radius := by
  have he : star z-(endpointCentre C k : ℂ) = star (z-endpointCentre C k) := by simp
  rw [mem_ball, dist_eq_norm, he, norm_star]
  simpa only [mem_ball, dist_eq_norm] using hz

theorem PhaseDisc.lower_side {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : PhaseDisc E) {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) (him : z.im < 0) :
    if bandRight k then 0 < (E.f z).im else (E.f z).im < 0 := by
  have hi : 0 < (star z).im := by simpa using neg_pos.mpr him
  have hh := (D.point (star z) (D.star_mem hz)).f_side hi
  rw [(D.point z hz).f_reflect] at hh
  cases hr : bandRight k <;> simpa [hr,Complex.star_def] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
