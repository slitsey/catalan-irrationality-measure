module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.InverseCoordinate

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

def reflectedScalar (f : ℂ → ℂ) (z : ℂ) : ℂ := star (f (star z))

theorem analytic_reflection_at {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (star z)) :
    AnalyticAt ℂ (reflectedScalar f) z := by
  change AnalyticAt ℂ (fun w => star (f (star w))) z
  apply analyticAt_iff_eventually_differentiableAt.mpr
  have he := (continuous_star.continuousAt (x := z)).tendsto.eventually hf.eventually_analyticAt
  filter_upwards [he] with w hw
  simpa only [reflectedScalar,star_star,Function.comp_def] using hw.differentiableAt.star_star

theorem airy_phase_star {z : ℂ} (hz : z.im ≠ 0) :
    AiryProof.phase (star z) = star (AiryProof.phase z) := by
  have harg : z.arg ≠ Real.pi := fun h => hz ((Complex.arg_eq_pi_iff.mp h).2)
  have hrat : star (3/2 : ℂ) = (3/2 : ℂ) := by
    simpa only [Complex.star_def,Complex.ofReal_div,Complex.ofReal_ofNat] using Complex.conj_ofReal (3/2 : ℝ)
  have hrat' : star (2/3 : ℂ) = (2/3 : ℂ) := by
    simpa only [Complex.star_def,Complex.ofReal_div,Complex.ofReal_ofNat] using Complex.conj_ofReal (2/3 : ℝ)
  have he : (star z)^(3/2 : ℂ) = star (z^star (3/2 : ℂ)) := Complex.conj_cpow z (3/2 : ℂ) harg
  rw [hrat] at he
  simp only [AiryProof.phase,he,star_mul,hrat']
  ring

theorem EndDisc.lower_phase {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0) :
    AiryProof.phase (E.f z) = (P.n0 : ℂ)/2*
      (phase C (activeFirst k) z-phase C (activeSecond k) z-reflectedScalar E.A z) := by
  have hs := B.phaseDisc.star_mem hz
  have hsi : 0 < (star z).im := by simpa only [Complex.star_def,Complex.conj_im] using neg_pos.mpr him
  have hh := (B.phases (star z) hs).phase_eq hsi
  rw [(B.phases z hz).f_reflect,airy_phase_star (B.phaseDisc.image_nonreal hz (ne_of_lt him))] at hh
  have he := congrArg star hh
  simpa [phase,not_le.mpr him,reflectedScalar] using he

theorem EndDisc.reflected_phases_analytic {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) :
    AnalyticAt ℂ (reflectedScalar E.A) z ∧ AnalyticAt ℂ (reflectedScalar E.G) z ∧
      ∀ a, AnalyticAt ℂ (reflectedScalar (E.H a)) z := by
  have hp := B.phases (star z) (B.phaseDisc.star_mem hz)
  exact ⟨analytic_reflection_at hp.A_analytic,analytic_reflection_at hp.G_analytic,
    fun a => analytic_reflection_at (hp.H_analytic a)⟩

theorem EndDisc.lower_sum {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0) :
    phase C (activeFirst k) z+phase C (activeSecond k) z = reflectedScalar E.G z := by
  have hs := B.phases (star z) (B.phaseDisc.star_mem hz)
  have hsi : 0 ≤ (star z).im := by simpa only [Complex.star_def,Complex.conj_im] using (neg_pos.mpr him).le
  have he := congrArg star (hs.sum_eq hsi)
  simpa [phase,not_le.mpr him,reflectedScalar] using he

theorem EndDisc.lower_passive {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0) (a : Fin 2) :
    phase C (passiveSheet k a) z = reflectedScalar (E.H a) z := by
  have hs := B.phases (star z) (B.phaseDisc.star_mem hz)
  have hsi : 0 ≤ (star z).im := by simpa only [Complex.star_def,Complex.conj_im] using (neg_pos.mpr him).le
  have he := congrArg star (hs.passive_eq a hsi)
  simpa [phase,not_le.mpr him,reflectedScalar] using he

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

