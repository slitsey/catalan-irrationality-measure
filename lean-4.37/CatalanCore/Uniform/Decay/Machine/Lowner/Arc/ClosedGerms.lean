module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

 theorem right_germ_Icc {f g : ℝ → ℂ} (he : f =ᶠ[𝓝[>] (0:ℝ)] g) (h0 : f 0=g 0) :
    f =ᶠ[𝓝[Icc (0:ℝ) 1] 0] g := by
  obtain ⟨U,hU,hz,hsub⟩ := mem_nhdsWithin.mp he
  filter_upwards [show ∀ᶠ x in 𝓝[Icc (0:ℝ) 1] 0, x ∈ U from nhdsWithin_le_nhds (hU.mem_nhds hz),
    self_mem_nhdsWithin] with x hx hxI
  by_cases hx0 : x=0
  · simpa only [hx0] using h0
  · exact hsub ⟨hx,lt_of_le_of_ne hxI.1 (Ne.symm hx0)⟩

 theorem left_germ_Icc {f g : ℝ → ℂ} (he : f =ᶠ[𝓝[<] (1:ℝ)] g) (h1 : f 1=g 1) :
    f =ᶠ[𝓝[Icc (0:ℝ) 1] 1] g := by
  obtain ⟨U,hU,hz,hsub⟩ := mem_nhdsWithin.mp he
  filter_upwards [show ∀ᶠ x in 𝓝[Icc (0:ℝ) 1] 1, x ∈ U from nhdsWithin_le_nhds (hU.mem_nhds hz),
    self_mem_nhdsWithin] with x hx hxI
  by_cases hx1 : x=1
  · simpa only [hx1] using h1
  · exact hsub ⟨hx,lt_of_le_of_ne hxI.2 hx1⟩

 theorem analytic_eq_of_real_left {f g : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x:ℂ)) (hg : AnalyticAt ℂ g (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝[<] x, f (t:ℂ)=g (t:ℂ)) : f =ᶠ[𝓝 (x:ℂ)] g := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[<] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change (t:ℂ) ≠ (x:ℂ)
    exact fun he => (ne_of_lt ht) (Complex.ofReal_injective he)
  exact (hf.frequently_eq_iff_eventually_eq hg).mp (ht.frequently he.frequently)

#print axioms right_germ_Icc
#print axioms left_germ_Icc
#print axioms analytic_eq_of_real_left
 theorem analytic_eq_of_real_right {f g : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x:ℂ)) (hg : AnalyticAt ℂ g (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝[>] x, f (t:ℂ)=g (t:ℂ)) : f =ᶠ[𝓝 (x:ℂ)] g := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change (t:ℂ) ≠ (x:ℂ)
    exact fun he => (ne_of_gt ht) (Complex.ofReal_injective he)
  exact (hf.frequently_eq_iff_eventually_eq hg).mp (ht.frequently he.frequently)

#print axioms analytic_eq_of_real_right
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


