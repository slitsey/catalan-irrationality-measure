module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.PrimitiveExtension

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

/-- A double pole without a residue term in the differential integrates to a simple pole,
with the additive constant recovered from the original upper primitive. -/
theorem primitive_of_pole_differential {W F : ℂ → ℂ} {a : ℂ}
    (hW : DifferentiableOn ℂ W upper) (hF : AnalyticAt ℂ F 0)
    (he : ∀ᶠ w in 𝓝[upper] (0 : ℂ), deriv W w = -a / w^2 + F w) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = a ∧
      ∀ᶠ w in 𝓝[upper] (0 : ℂ), W w = G w / w := by
  let V : ℂ → ℂ := fun w => W w - a / w
  have hV : DifferentiableOn ℂ V upper := by
    intro w hw
    exact ((hW.differentiableAt (upper_open.mem_nhds hw)).sub
      ((differentiableAt_const a).div differentiableAt_id (upper_ne_zero hw))).differentiableWithinAt
  have hVe : ∀ᶠ w in 𝓝[upper] (0 : ℂ), deriv V w = F w := by
    filter_upwards [he, self_mem_nhdsWithin] with w hw hwu
    have hdiv := (hasDerivAt_const w a).div (hasDerivAt_id w) (upper_ne_zero hwu)
    have hh := ((hW.differentiableAt (upper_open.mem_nhds hwu)).hasDerivAt).sub hdiv
    change HasDerivAt V _ w at hh
    rw [hh.deriv, hw]
    simp
  obtain ⟨K, hK, hKe⟩ := extend_primitive_across_real 0 hV hF hVe
  refine ⟨fun w => a + w * K w, analyticAt_const.add (analyticAt_id.mul hK), by simp, ?_⟩
  filter_upwards [hKe, self_mem_nhdsWithin] with w hw hwu
  have hw0 := upper_ne_zero hwu
  change K w = W w - a/w at hw
  field_simp [hw0] at hw ⊢
  linear_combination -hw

/-- A simple-pole germ gives an injective upper neighborhood and the positive-locus height limit. -/
theorem upper_simple_pole_end {W G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hg : G 0 ≠ 0)
    (he : W =ᶠ[𝓝[upper] (0 : ℂ)] (fun w => G w / w)) :
    (∃ U : Set ℂ, U ∈ 𝓝 (0 : ℂ) ∧ InjOn W (U ∩ upper)) ∧
      Tendsto (fun w => ((W w).im : WithTop ℝ))
        (𝓝[{w | w ∈ upper ∧ (W w).re = 0 ∧ 0 < (W w).im}] (0 : ℂ)) (𝓝 ⊤) := by
  obtain ⟨⟨U, hUo, hU0, hUi⟩, hlim⟩ := simple_pole_end hG hg
  have he' := eventually_nhdsWithin_iff.mp he
  obtain ⟨V, hV, hVs⟩ := Filter.eventually_iff_exists_mem.mp he'
  constructor
  · refine ⟨U ∩ V, inter_mem (hUo.mem_nhds hU0) hV, ?_⟩
    intro w hw v hv hEq
    apply hUi ⟨hw.1.1, by simpa using upper_ne_zero hw.2⟩ ⟨hv.1.1, by simpa using upper_ne_zero hv.2⟩
    rw [← hVs w hw.1.2 hw.2, ← hVs v hv.1.2 hv.2]
    exact hEq
  · let S : Set ℂ := {w | w ∈ upper ∧ (W w).re = 0 ∧ 0 < (W w).im}
    have hsu : S ⊆ upper := fun w hw => hw.1
    have heS : W =ᶠ[𝓝[S] (0 : ℂ)] (fun w => G w / w) := he.filter_mono (nhdsWithin_mono _ hsu)
    have hp : Tendsto (id : ℂ → ℂ) (𝓝[S] (0 : ℂ)) (𝓝[polePositive G] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [heS, self_mem_nhdsWithin] with w hw hws
      change w ∈ polePositive G
      exact ⟨upper_ne_zero hws.1, by rw [← hw]; exact hws.2.1, by rw [← hw]; exact hws.2.2⟩
    apply (hlim.comp hp).congr'
    filter_upwards [heS] with w hw
    simp only [Function.comp_apply, id_eq, hw]

#print axioms primitive_of_pole_differential
#print axioms upper_simple_pole_end

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux


