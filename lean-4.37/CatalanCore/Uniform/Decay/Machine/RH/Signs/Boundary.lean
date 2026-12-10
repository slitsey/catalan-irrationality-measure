module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Metric

/-- An analytic continuation of the derivative determines the real boundary derivative
of a continuous holomorphic function on the upper half plane. -/
theorem hasDerivAt_real_boundary {f F : ℂ → ℂ} {x : ℝ}
    (hf : ContinuousOn f {z | 0 ≤ z.im}) (hF : AnalyticAt ℂ F (x : ℂ))
    (hder : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → HasDerivAt f (F z) z) :
    HasDerivAt (fun t : ℝ => f t) (F x) x := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hF.eventually_analyticAt.and hder)
  have hFa : DifferentiableOn ℂ F (ball (x : ℂ) r) := by
    intro z hz
    exact (hb hz).1.differentiableAt.differentiableWithinAt
  obtain ⟨G, hG⟩ := hFa.isExactOn_ball
  let U : Set ℂ := ball (x : ℂ) r ∩ {z | 0 < z.im}
  let V : Set ℂ := ball (x : ℂ) r ∩ {z | 0 ≤ z.im}
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_ball (x : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hfd : DifferentiableOn ℂ f U := by
    intro z hz
    exact ((hb hz.1).2 hz.2).differentiableAt.differentiableWithinAt
  have hGd : DifferentiableOn ℂ G U := by
    intro z hz
    exact (hG z hz.1).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc⟩ := hUo.exists_eq_add_of_deriv_eq hUc hfd hGd (by
    intro z hz
    exact ((hb hz.1).2 hz.2).deriv.trans (hG z hz.1).deriv.symm)
  have hUV : U ⊆ V := fun z hz => ⟨hz.1, show 0 ≤ z.im from le_of_lt hz.2⟩
  have hVc : V ⊆ closure U := by
    intro z hz
    apply isOpen_ball.inter_closure
    exact ⟨hz.1, by simpa only [Complex.closure_setOfPred_lt_im] using hz.2⟩
  have hGc : ContinuousOn G V := fun z hz =>
    (hG z hz.1).continuousAt.continuousWithinAt
  have heq : EqOn f (fun z => G z + c) V := hc.of_subset_closure
    (hf.mono inter_subset_right)
    (hGc.add continuousOn_const)
    hUV hVc
  have hevent : (fun t : ℝ => f t) =ᶠ[𝓝 x] (fun t : ℝ => G t + c) := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 x) (𝓝 (x : ℂ)) :=
      Complex.continuous_ofReal.continuousAt
    filter_upwards [ht.eventually (ball_mem_nhds (x : ℂ) hr)] with t ht
    exact heq ⟨ht, by simp⟩
  exact ((hG (x : ℂ) (mem_ball_self hr)).comp_ofReal.add_const c).congr_of_eventuallyEq
    hevent

end CatalanCore.Uniform.Decay.Machine.RH


