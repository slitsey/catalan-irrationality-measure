module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcLog
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex

/-- Equality on the real parameter interval determines a local analytic arc germ. -/
theorem analytic_eq_on_real_interval {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htU : (t : ℂ) ∈ U)
    (hreal : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) ∈ U → f (r : ℂ) = g (r : ℂ)) : U.EqOn f g := by
  have hcast : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [mem_compl_iff, mem_singleton_iff, ofReal_inj] using hr
  have hcastFull : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 t) (𝓝 (t : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  have hev : ∀ᶠ r : ℝ in 𝓝[≠] t, f (r : ℂ) = g (r : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht),
      nhdsWithin_le_nhds (hcastFull.eventually (hU.mem_nhds htU))] with r hr hrU
    exact hreal r hr hrU
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hconn htU (hcast.frequently hev.frequently)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.analytic_eq_on_real_interval
