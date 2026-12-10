module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex Matrix
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem analytic_matrix_eqOn_of_real {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {x : ℝ} (hx : (x : ℂ) ∈ U) {F G : ℂ → Mat}
    (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    (he : ∀ y : ℝ, (y : ℂ) ∈ U → F y = G y) : Set.EqOn F G U := by
  have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact Complex.ofReal_injective.ne hy
  have hr : ∀ᶠ y : ℝ in 𝓝[≠] x, F y = G y := by
    have hnear := Complex.continuous_ofReal.continuousAt.tendsto.eventually (hU.mem_nhds hx)
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with y hy
    exact he y hy
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hUc hx (ht.frequently hr.frequently)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
