module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.FiniteEnd
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Infinity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

theorem zero_sphere_end {W G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hg : G 0 ≠ 0)
    (he : W =ᶠ[𝓝[upper] (0 : ℂ)] (fun w => G w / w)) :
    Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ)) (endFilter W (0 : ℂ)) (𝓝 ⊤) ∧
    ∃ U ∈ 𝓝 ((0 : ℂ) : OnePoint ℂ), Set.InjOn (fun q : Arc.Locus W => W q.val)
      {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U} := by
  obtain ⟨⟨U, hU, hUi⟩, hheight⟩ := upper_simple_pole_end hG hg he
  constructor
  · have hval : Tendsto (Subtype.val : Upper → ℂ) (endFilter W (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      unfold endFilter
      rw [comap_sphereEmbed_coe]
      exact tendsto_comap.mono_left inf_le_left
    have hp : ∀ᶠ q in endFilter W (0 : ℂ), q ∈ positiveUpper W :=
      (Filter.eventually_mem_principal _).filter_mono inf_le_right
    have ht : Tendsto (Subtype.val : Upper → ℂ) (endFilter W (0 : ℂ))
        (𝓝[{w | w ∈ upper ∧ (W w).re = 0 ∧ 0 < (W w).im}] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hval, ?_⟩
      filter_upwards [hp] with q hq
      exact ⟨q.property, hq⟩
    simpa only [Function.comp_def] using hheight.comp ht
  · refine ⟨((↑) : ℂ → OnePoint ℂ) '' U, OnePoint.isOpenEmbedding_coe.image_mem_nhds.mpr hU, ?_⟩
    intro q hq v hv heq
    have hqu : q.val ∈ U := by
      change (q.val : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' U at hq
      obtain ⟨z, hz, hez⟩ := hq
      exact (OnePoint.coe_injective hez) ▸ hz
    have hvu : v.val ∈ U := by
      change (v.val : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' U at hv
      obtain ⟨z, hz, hez⟩ := hv
      exact (OnePoint.coe_injective hez) ▸ hz
    exact Subtype.ext (hUi ⟨hqu, q.property.1⟩ ⟨hvu, v.property.1⟩ heq)

theorem infinity_sphere_end {W G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hg : G 0 ≠ 0)
    (he : (fun w => W (deck w)) =ᶠ[𝓝[upper] (0 : ℂ)] (fun w => G w / w)) :
    Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ))
      (endFilter W OnePoint.infty) (𝓝 ⊤) ∧
    ∃ U ∈ 𝓝 (OnePoint.infty : OnePoint ℂ), Set.InjOn (fun q : Arc.Locus W => W q.val)
      {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U} := by
  let V : ℂ → ℂ := fun w => W (deck w)
  obtain ⟨⟨U, hU, hUi⟩, hheight⟩ := upper_simple_pole_end hG hg he
  constructor
  · have hval : Tendsto (fun q : Upper => deck q.val) (endFilter W OnePoint.infty) (𝓝 (0 : ℂ)) :=
      deck_tendsto_sphere_infty.mono_left inf_le_left
    have hp : ∀ᶠ q in endFilter W OnePoint.infty, q ∈ positiveUpper W :=
      (Filter.eventually_mem_principal _).filter_mono inf_le_right
    have ht : Tendsto (fun q : Upper => deck q.val) (endFilter W OnePoint.infty)
        (𝓝[{w | w ∈ upper ∧ (V w).re = 0 ∧ 0 < (V w).im}] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hval, ?_⟩
      filter_upwards [hp] with q hq
      exact ⟨deck_mem_upper q.property, by simpa only [V, deck_deck, positiveUpper, Set.mem_setOf_eq] using hq⟩
    simpa only [Function.comp_def, deck_deck] using hheight.comp ht
  · have hset : {q : Upper | deck q.val ∈ U} ∈
        Filter.comap sphereEmbed (𝓝 (OnePoint.infty : OnePoint ℂ)) :=
      deck_tendsto_sphere_infty.eventually hU
    obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.mp hset
    refine ⟨S, hS, ?_⟩
    intro q hq v hv heq
    have hqu : deck q.val ∈ U := hsub hq
    have hvu : deck v.val ∈ U := hsub hv
    have heq' : W (deck (deck q.val)) = W (deck (deck v.val)) := by simpa only [deck_deck] using heq
    have hh := hUi ⟨hqu, deck_mem_upper q.property.1⟩ ⟨hvu, deck_mem_upper v.property.1⟩ heq'
    apply Subtype.ext
    simpa only [deck_deck] using congrArg deck hh

#print axioms zero_sphere_end
#print axioms infinity_sphere_end

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

