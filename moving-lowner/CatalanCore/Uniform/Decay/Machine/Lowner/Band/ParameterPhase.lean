module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ParameterCoordinate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.SquareAxisPhase

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux LownerSheet

theorem phase_parameter_axis_germ (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (a : ℝ) (hp : CoverAux.eval d.P (a : ℂ) ≠ 0) (h1 : a ≠ 1) (he : a ≠ d.e)
    {Q γ : ℂ → ℂ} {e : ℝ} (hQ : AnalyticAt ℂ Q (e : ℂ)) (hQ0 : Q (e : ℂ) = 0)
    (haxis : ∀ t ∈ Icc (0 : ℝ) 1, Q (t : ℂ) ∈ closure quarter ∧ ((Q (t : ℂ))^2).im = 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ (t : ℂ)).re = a+((Q (t : ℂ))^2).re) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (e : ℂ) ∧ E (e : ℂ) = rawPhase d Θ a ∧
      (fun t : ℝ => E (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] e]
        (fun t => rawPhase d Θ (γ (t : ℂ)).re) := by
  obtain ⟨K,hK,hK0,r,hr,haxisK⟩ := raw_phase_square_axis_germ d h hΘ hexp a hp h1 he
  let E : ℂ → ℂ := fun z => K (Q z)
  have hE : AnalyticAt ℂ E (e : ℂ) :=
    (show AnalyticAt ℂ K (Q (e : ℂ)) by rw [hQ0]; exact hK).comp hQ
  have hQt : Tendsto (fun t : ℝ => Q (t : ℂ)) (𝓝[Icc (0 : ℝ) 1] e) (𝓝 (0 : ℂ)) := by
    have hh := hQ.continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto
    rw [hQ0] at hh
    simpa only [Function.comp_def] using hh.mono_left nhdsWithin_le_nhds
  refine ⟨E,hE,by dsimp [E]; rw [hQ0,hK0],?_⟩
  filter_upwards [hQt.eventually (ball_mem_nhds (0 : ℂ) hr),self_mem_nhdsWithin] with t ht hti
  dsimp only [E]
  rw [haxisK _ ⟨ht,(haxis t hti).1⟩ (haxis t hti).2,← hγ t hti]

theorem realParameter_phase_left_germ (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (a b : ℝ) (hab : a < b)
    (hp : CoverAux.eval d.P (a : ℂ) ≠ 0) (h1 : a ≠ 1) (he : a ≠ d.e) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0 = rawPhase d Θ a ∧
      (fun t : ℝ => E (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] 0]
        (fun t => rawPhase d Θ (realParameter a b (t : ℂ)).re) := by
  apply phase_parameter_axis_germ d h hΘ hexp a hp h1 he
    (bandLeftCoordinate_analytic a b) (bandLeftCoordinate_zero a b) (bandLeftCoordinate_axis a b)
  intro t _
  simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re (bandLeftCoordinate_square a b hab (t : ℂ))

theorem realParameter_phase_right_germ (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (a b : ℝ) (hab : a < b)
    (hp : CoverAux.eval d.P (b : ℂ) ≠ 0) (h1 : b ≠ 1) (he : b ≠ d.e) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E 1 ∧ E 1 = rawPhase d Θ b ∧
      (fun t : ℝ => E (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] 1]
        (fun t => rawPhase d Θ (realParameter a b (t : ℂ)).re) := by
  apply phase_parameter_axis_germ d h hΘ hexp b hp h1 he
    (bandRightCoordinate_analytic a b) (bandRightCoordinate_one a b) (bandRightCoordinate_axis a b)
  intro t _
  simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re (bandRightCoordinate_square a b hab (t : ℂ))

#print axioms realParameter_phase_left_germ
#print axioms realParameter_phase_right_germ

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
