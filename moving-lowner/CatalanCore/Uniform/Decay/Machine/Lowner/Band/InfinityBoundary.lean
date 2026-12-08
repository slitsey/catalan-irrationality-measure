module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityLevel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Deck
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Closed

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

/-- An analytic reciprocal germ determines the actual continuous real bank,
without any assumption on the arbitrary values below the cover. -/
theorem analytic_deck_closed_punctured_germ {F G : ℂ → ℂ}
    (hF : ContinuousOn F upper)
    (hG : ∀ᶠ u in 𝓝 (0 : ℂ), u ≠ 0 → AnalyticAt ℂ G u)
    (he : (fun u => F (deck u)) =ᶠ[𝓝[upper] (0 : ℂ)] G) :
    ∀ᶠ u in 𝓝 (0 : ℂ), 0 ≤ u.im → u ≠ 0 →
      continuedPotential F (deck u) = G u := by
  have hl := eventually_nhds_nhdsWithin.mpr he
  have hp := eventually_nhdsWithin_iff.mp he
  filter_upwards [hl,hp,hG] with u hloc hpoint hGu hui hu0
  have hGu := hGu hu0
  by_cases hu : 0 < u.im
  · rw [continuedPotential_eq hF (deck_mem_upper hu)]
    exact hpoint hu
  · have hui0 : u.im = 0 := le_antisymm (le_of_not_gt hu) hui
    have hue : u = (u.re : ℂ) := by apply Complex.ext <;> simp [hui0]
    have hj : u.re ≠ 0 := by intro hh; apply hu0; rw [hue,hh,Complex.ofReal_zero]
    let j : ℝ := -u.re⁻¹
    have hj0 : j ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hj)
    have hdeck : deck (j : ℂ) = u := by simp only [j,deck,Complex.ofReal_neg,Complex.ofReal_inv,inv_neg,inv_inv,neg_neg]; exact hue.symm
    have ht := deck_tendsto_upper_real hj0
    rw [show ((-j⁻¹ : ℝ) : ℂ) = u by simpa only [deck,Complex.ofReal_neg,Complex.ofReal_inv] using hdeck] at ht
    have hg := hGu.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
    have hh : (fun w => F w) =ᶠ[𝓝[upper] (j : ℂ)] (fun w => G (deck w)) := by
      filter_upwards [ht.eventually hloc] with w hw
      simpa only [deck_deck] using hw
    have hv : Tendsto F (𝓝[upper] (j : ℂ)) (𝓝 (G u)) := hg.congr' hh.symm
    have hdj : deck u = (j : ℂ) := by rw [hue]; simp [deck,j]
    rw [hdj]
    exact extendFrom_eq (real_mem_closure_upper j) hv

theorem analytic_deck_closed_germ {F G : ℂ → ℂ}
    (hF : ContinuousOn F upper) (hG : AnalyticAt ℂ G 0)
    (he : (fun u => F (deck u)) =ᶠ[𝓝[upper] (0 : ℂ)] G) :
    ∀ᶠ u in 𝓝 (0 : ℂ), 0 ≤ u.im → u ≠ 0 →
      continuedPotential F (deck u) = G u := by
  apply analytic_deck_closed_punctured_germ hF _ he
  filter_upwards [hG.eventually_analyticAt] with u hu _
  exact hu

#print axioms analytic_deck_closed_germ

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
