module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Metric

/-- An analytic derivative and a continuous trace determine a local analytic extension.
The open set need only be preconnected, so this applies in a half disc or a quadrant. -/
theorem exists_analytic_extension_of_derivative {f F : ℂ → ℂ} {e : ℂ} {r : ℝ}
    {U V : Set ℂ} (hr : 0 < r) (hF : DifferentiableOn ℂ F (ball e r))
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUV : U ⊆ V)
    (hVball : V ⊆ ball e r) (hVcl : V ⊆ closure U)
    (hf : ContinuousOn f V) (hder : ∀ z ∈ U, HasDerivAt f (F z) z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G e ∧ EqOn f G V ∧
      ∀ z ∈ ball e r, HasDerivAt G (F z) z := by
  obtain ⟨g, hg⟩ := hF.isExactOn_ball
  have hgb : DifferentiableOn ℂ g (ball e r) :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have hfd : DifferentiableOn ℂ f U :=
    fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
  have hgd : DifferentiableOn ℂ g U := hgb.mono (hUV.trans hVball)
  obtain ⟨c, hc⟩ := hU.exists_eq_add_of_deriv_eq hUc hfd hgd (by
    intro z hz
    exact (hder z hz).deriv.trans (hg z (hVball (hUV hz))).deriv.symm)
  refine ⟨fun z => g z + c, (hgb.analyticAt (ball_mem_nhds e hr)).add analyticAt_const, ?_, ?_⟩
  · have hgc : ContinuousOn g V := hgb.continuousOn.mono hVball
    exact hc.of_subset_closure hf (hgc.add continuousOn_const) hUV hVcl
  · intro z hz
    exact (hg z hz).add_const c

end CatalanCore.Uniform.Decay.Machine.RH

