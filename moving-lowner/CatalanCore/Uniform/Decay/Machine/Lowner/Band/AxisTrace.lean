module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterAxis

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem mem_closure_quarter_of_nonneg {u : ℂ} (hr : 0 ≤ u.re) (hi : 0 ≤ u.im) :
    u ∈ closure quarter := by
  have hh := mem_closure_image (f := fun v : ℂ => u+v)
    (continuous_const.add continuous_id).continuousAt zero_mem_closure_quarter
  have hs : (fun v : ℂ => u+v) '' quarter ⊆ quarter := by
    rintro _ ⟨v,hv,rfl⟩
    constructor <;> simp only [Complex.add_re,Complex.add_im] <;> linarith [hv.1,hv.2]
  simpa only [add_zero] using closure_mono hs hh

theorem quarter_raw_boundary_germ (d : Data) (h : d.Admissible) {j : ℝ} (hj : 0 < j)
    {F V : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (he : EqOn V (fun u => continuedPotential F (quarterLift d j u))
      (ball (0 : ℂ) r ∩ closure quarter)) :
    ∃ s > 0, ∀ u ∈ ball (0 : ℂ) s ∩ closure quarter, (u^2).im = 0 →
      V u = rawPhase d F (d.realProjection j+(u^2).re) := by
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp (quarterLift_axis_raw d h hj)
  refine ⟨min r R,lt_min hr hR,?_⟩
  intro u hu hui
  have hru : u ∈ ball (0 : ℂ) r := ball_subset_ball (min_le_left _ _) hu.1
  have hRu : u ∈ ball (0 : ℂ) R := ball_subset_ball (min_le_right _ _) hu.1
  rw [he ⟨hru,hu.2⟩]
  change continuedPotential F (quarterLift d j u) = _
  rw [hball (mem_ball.mp hRu) hui]
  rfl

theorem quarter_raw_potential_germ (d : Data) (h : d.Admissible) {j : ℝ} (hj : 0 < j)
    {W V : ℂ → ℂ} (hW : ContinuousOn W upper)
    (hc : ContinuousOn (continuedPotential W) finiteClosedUpper) (hV : AnalyticAt ℂ V 0)
    (he : V =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => W (quarterLift d j u))) :
    ∃ r > 0, ∀ u ∈ ball (0 : ℂ) r ∩ closure quarter, (u^2).im = 0 →
      (V u).re = rawTrace d W (d.realProjection j+(u^2).re) := by
  obtain ⟨s,hs,hseq⟩ := quarter_potential_boundary_germ d h hj.ne' hW hc hV he
  obtain ⟨r,hr,heq⟩ := quarter_raw_boundary_germ d h hj hs hseq
  refine ⟨r,hr,?_⟩
  intro u hu hui
  rw [heq u hu hui]
  rfl

theorem quarter_raw_phase_germ (d : Data) (h : d.Admissible) {j : ℝ} (hj : 0 < j)
    {Θ K : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hK : AnalyticAt ℂ K 0)
    (hKe : K =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => Θ (quarterLift d j u))) :
    ∃ r > 0, ∀ u ∈ ball (0 : ℂ) r ∩ closure quarter, (u^2).im = 0 →
      K u = rawPhase d Θ (d.realProjection j+(u^2).re) := by
  have heq : K =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => continuedPotential Θ (quarterLift d j u)) := by
    filter_upwards [hKe,self_mem_nhdsWithin] with u hu huq
    rw [hu,continuedPotential_eq hΘ (quarterLift_mem_upper d h hj.ne' huq)]
  obtain ⟨s,hs,hseq⟩ := quarter_continuous_boundary_germ d h j
    (continued_phase_continuous d h hΘ hexp) (quarterLift_unchargedClosed d h hj.ne' hp h1 he) hK heq
  exact quarter_raw_boundary_germ d h hj hs hseq

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
