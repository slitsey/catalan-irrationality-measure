module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterRoots

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem analytic_quarter_germ_eq {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : f =ᶠ[𝓝[quarter] (0 : ℂ)] g) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  haveI : NeBot (𝓝[quarter] (0 : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp zero_mem_closure_quarter
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  apply he.frequently.filter_mono
  apply nhdsWithin_mono
  intro u hu
  change u ≠ 0
  intro heq
  simpa [heq,quarter] using hu

theorem quarter_phase_extension (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ} {v : ℂ}
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hv : Tendsto Θ (𝓝[upper] (j : ℂ)) (𝓝 v)) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ K 0 = v ∧
      K =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => Θ (quarterLift d j u)) ∧
      (fun u => Complex.exp (K u)) =ᶠ[𝓝 (0 : ℂ)] quarterExp d j := by
  haveI : NeBot (𝓝[quarter] (0 : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp zero_mem_closure_quarter
  have ha := quarterExp_analytic d h hj hp h1 he
  have hlim := hv.comp (quarterLift_tendsto_upper d h hj)
  have heq : (fun u => Complex.exp (Θ (quarterLift d j u))) =ᶠ[𝓝[quarter] (0 : ℂ)] quarterExp d j := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hexp _ (quarterLift_mem_upper d h hj hu),quarterExp_eq_cover d h hj hu]
  have hval : quarterExp d j 0 = Complex.exp v :=
    tendsto_nhds_unique_of_eventuallyEq ha.continuousAt.continuousWithinAt
      (Complex.continuous_exp.continuousAt.tendsto.comp hlim) heq.symm
  obtain ⟨K,hK,hK0,hKe⟩ := quarter_log_extension ha hval hlim heq
  refine ⟨K,hK,hK0,hKe,analytic_quarter_germ_eq hK.cexp' ha ?_⟩
  filter_upwards [hKe,heq] with u hku heu
  rw [hku]
  exact heu

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
