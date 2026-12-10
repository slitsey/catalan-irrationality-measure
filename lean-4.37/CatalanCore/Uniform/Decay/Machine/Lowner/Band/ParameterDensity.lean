module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ParameterPhase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PhaseSign
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealParameterRange

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux LownerSheet

noncomputable def affinePhaseDensity (A B : ℝ) (E : ℂ → ℂ) (z : ℂ) : ℂ :=
  (A : ℂ)-(B : ℂ)*I*E z

theorem affinePhaseDensity_value (A B : ℝ) {E : ℂ → ℂ} {z : ℂ} (he : (E z).re = 0) :
    affinePhaseDensity A B E z = ((A+B*(E z).im : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [affinePhaseDensity,Complex.mul_re,Complex.mul_im,he] <;> ring

theorem affinePhaseDensity_analytic (A B : ℝ) {E : ℂ → ℂ} {z : ℂ} (hE : AnalyticAt ℂ E z) :
    AnalyticAt ℂ (affinePhaseDensity A B E) z :=
  analyticAt_const.sub ((analyticAt_const.mul analyticAt_const).mul hE)

theorem affinePhaseDensity_parameter_germ (d : Data) {Θ E γ : ℂ → ℂ} {e : ℝ}
    (hE : (fun t : ℝ => E (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] e]
      (fun t => rawPhase d Θ (γ (t : ℂ)).re))
    (hreal : ∀ t ∈ Icc (0 : ℝ) 1, (rawPhase d Θ (γ (t : ℂ)).re).re = 0)
    (A B : ℝ) :
    (fun t : ℝ => affinePhaseDensity A B E (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] e]
      (fun t => (rawDensity d Θ A B (γ (t : ℂ)).re : ℂ)) := by
  filter_upwards [hE,self_mem_nhdsWithin] with t ht hti
  rw [affinePhaseDensity_value A B (by rw [ht]; exact hreal t hti),ht]
  rfl

/-- The variable band density pulled back along the quadratic-ended real
leg has analytic germs at both endpoints, with the actual endpoint values.
The two real coefficients include either physical sheet and node baseline. -/
theorem BandCertificate.realParameter_density_endpoint_germs {d : Data}
    (c : BandCertificate d) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) (hab : iv.1 < iv.2) (A B : ℝ) :
    ∃ L R : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ AnalyticAt ℂ R 1 ∧
      L 0 = (rawDensity d Θ A B iv.1 : ℂ) ∧ R 1 = (rawDensity d Θ A B iv.2 : ℂ) ∧
      ((fun t : ℝ => L (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] 0]
        (fun t => (rawDensity d Θ A B (realParameter iv.1 iv.2 (t : ℂ)).re : ℂ))) ∧
      ((fun t : ℝ => R (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] 1]
        (fun t => (rawDensity d Θ A B (realParameter iv.1 iv.2 (t : ℂ)).re : ℂ))) := by
  have hua := c.closed_uncharged h hu hiv (left_mem_Icc.mpr hab.le)
  have hub := c.closed_uncharged h hu hiv (right_mem_Icc.mpr hab.le)
  obtain ⟨EL,hEL,hEL0,hELe⟩ := realParameter_phase_left_germ d h hΘ hexp iv.1 iv.2 hab hua.1 hua.2.1 hua.2.2
  obtain ⟨ER,hER,hER1,hERe⟩ := realParameter_phase_right_germ d h hΘ hexp iv.1 iv.2 hab hub.1 hub.2.1 hub.2.2
  have hphase := c.phase_real_closed h hu hΘ hexp hiv hab
  have hparam : ∀ t ∈ Icc (0 : ℝ) 1,
      (rawPhase d Θ (realParameter iv.1 iv.2 (t : ℂ)).re).re = 0 := by
    intro t ht
    apply hphase
    exact (realSmoothLeg_range_real iv.1 iv.2 hab (show realParameter iv.1 iv.2 (t : ℂ) ∈
      (realSmoothLeg iv.1 iv.2 hab).range from ⟨t,ht,rfl⟩)).2
  refine ⟨affinePhaseDensity A B EL,affinePhaseDensity A B ER,
    affinePhaseDensity_analytic A B hEL,affinePhaseDensity_analytic A B hER,?_,?_,?_,?_⟩
  · rw [affinePhaseDensity_value A B (by rw [hEL0]; exact hphase _ (left_mem_Icc.mpr hab.le)),hEL0]
    rfl
  · rw [affinePhaseDensity_value A B (by rw [hER1]; exact hphase _ (right_mem_Icc.mpr hab.le)),hER1]
    rfl
  · exact affinePhaseDensity_parameter_germ d hELe hparam A B
  · exact affinePhaseDensity_parameter_germ d hERe hparam A B

#print axioms BandCertificate.realParameter_density_endpoint_germs

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
