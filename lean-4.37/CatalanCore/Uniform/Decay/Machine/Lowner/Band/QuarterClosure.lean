module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterInverse
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Closed

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem quarter_closure_eq {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (ball (0 : ℂ) R ∩ closure quarter))
    (hg : ContinuousOn g (ball (0 : ℂ) R ∩ closure quarter))
    (he : f =ᶠ[𝓝[quarter] (0 : ℂ)] g) :
    ∃ r > 0, EqOn f g (ball (0 : ℂ) r ∩ closure quarter) := by
  obtain ⟨s,hs,hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  let r := min R s
  have hr : 0 < r := lt_min hR hs
  have hsub : ball (0 : ℂ) r ∩ closure quarter ⊆ ball (0 : ℂ) R ∩ closure quarter :=
    inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))
  have heq : EqOn f g (ball (0 : ℂ) r ∩ quarter) := by
    intro u hu
    exact hball ((mem_ball.mp hu.1).trans_le (min_le_right _ _)) hu.2
  refine ⟨r,hr,heq.of_subset_closure (hf.mono hsub) (hg.mono hsub) ?_ isOpen_ball.inter_closure⟩
  exact inter_subset_inter_right _ subset_closure

theorem quarterLift_closed_upper (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ closure quarter → quarterLift d j u ∈ finiteClosedUpper := by
  have hzero : quarterLift d j 0 ≠ 0 := by rw [quarterLift_zero d h j]; exact_mod_cast hj
  filter_upwards [(quarterLift_analytic d h j).eventually_analyticAt,
    (quarterLift_analytic d h j).continuousAt.eventually_ne hzero] with u hu hun huq
  refine ⟨?_,hun⟩
  have hh := mem_closure_image hu.continuousAt huq
  have hsub : quarterLift d j '' quarter ⊆ upper := by
    rintro _ ⟨v,hv,rfl⟩
    exact quarterLift_mem_upper d h hj hv
  have hp := closure_mono hsub hh
  change quarterLift d j u ∈ closure {w : ℂ | 0 < w.im} at hp
  rw [Complex.closure_setOfPred_lt_im] at hp
  exact hp

theorem quarter_potential_boundary_germ (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    {W V : ℂ → ℂ} (hW : ContinuousOn W upper)
    (hc : ContinuousOn (continuedPotential W) finiteClosedUpper)
    (hV : AnalyticAt ℂ V 0)
    (he : V =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => W (quarterLift d j u))) :
    ∃ r > 0, EqOn V (fun u => continuedPotential W (quarterLift d j u))
      (ball (0 : ℂ) r ∩ closure quarter) := by
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp
    (hV.eventually_analyticAt.and ((quarterLift_analytic d h j).eventually_analyticAt.and
      (quarterLift_closed_upper d h hj)))
  have hVc : ContinuousOn V (ball (0 : ℂ) R ∩ closure quarter) :=
    fun u hu => (hball (mem_ball.mp hu.1)).1.continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun u => continuedPotential W (quarterLift d j u))
      (ball (0 : ℂ) R ∩ closure quarter) := by
    have hLc : ContinuousOn (quarterLift d j) (ball (0 : ℂ) R ∩ closure quarter) :=
      fun u hu => (hball (mem_ball.mp hu.1)).2.1.continuousAt.continuousWithinAt
    apply hc.comp hLc
    intro u hu
    exact (hball (mem_ball.mp hu.1)).2.2 hu.2
  apply quarter_closure_eq hR hVc hFc
  filter_upwards [he,self_mem_nhdsWithin] with u hu huq
  rw [hu,continuedPotential_eq hW (quarterLift_mem_upper d h hj huq)]

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
