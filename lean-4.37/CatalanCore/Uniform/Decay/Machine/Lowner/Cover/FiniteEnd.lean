module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.EndLocal
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Exhaustion
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.SphereFilters
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Ends

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

/-- The literal neighborhood filter used in Arc.Ends, on the sphere model. -/
noncomputable def endFilter (W : ℂ → ℂ) (p : OnePoint ℂ) : Filter Upper :=
  Filter.comap sphereEmbed (𝓝 p) ⊓ 𝓟 (positiveUpper W)

/-- An analytic noncritical extension at the finite crossing gives its full end model. -/
theorem finite_sphere_end {W K : ℂ → ℂ} (j : ℝ) (hK : AnalyticAt ℂ K (j : ℂ))
    (hd : deriv K (j : ℂ) ≠ 0) (he : K =ᶠ[𝓝[upper] (j : ℂ)] W) :
    Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ)) (endFilter W (j : ℂ))
      (𝓝 ((K (j : ℂ)).im : WithTop ℝ)) ∧
    ∃ U ∈ 𝓝 ((j : ℂ) : OnePoint ℂ),
      Set.InjOn (fun q : Arc.Locus W => W q.val)
        {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U} := by
  obtain ⟨U, hUo, hUj, hUi, hheight⟩ := analytic_regular_end hK hd
  constructor
  · have hval : Tendsto (Subtype.val : Upper → ℂ) (endFilter W (j : ℂ)) (𝓝 (j : ℂ)) := by
      unfold endFilter
      rw [comap_sphereEmbed_coe]
      exact tendsto_comap.mono_left inf_le_left
    have hvalU : Tendsto (Subtype.val : Upper → ℂ) (endFilter W (j : ℂ)) (𝓝[upper] (j : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hval, Filter.Eventually.of_forall fun q => q.property⟩
    apply (hheight.comp hval).congr'
    filter_upwards [hvalU.eventually he] with q hq
    simp only [Function.comp_apply, hq]
  · obtain ⟨V, hV, hVs⟩ := Filter.eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp he)
    let B : Set ℂ := U ∩ V
    have hB : B ∈ 𝓝 (j : ℂ) := inter_mem (hUo.mem_nhds hUj) hV
    refine ⟨((↑) : ℂ → OnePoint ℂ) '' B, OnePoint.isOpenEmbedding_coe.image_mem_nhds.mpr hB, ?_⟩
    intro q hq v hv heq
    have hqb : q.val ∈ B := by
      change (q.val : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' B at hq
      obtain ⟨z, hz, hez⟩ := hq
      exact (OnePoint.coe_injective hez) ▸ hz
    have hvb : v.val ∈ B := by
      change (v.val : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' B at hv
      obtain ⟨z, hz, hez⟩ := hv
      exact (OnePoint.coe_injective hez) ▸ hz
    apply Subtype.ext
    apply hUi hqb.1 hvb.1
    rw [hVs q.val hqb.2 q.property.1, hVs v.val hvb.2 v.property.1]
    exact heq

/-- The positive-locus predicate agrees with the arc implementation. -/
theorem positiveUpper_eq_arc (W : ℂ → ℂ) : positiveUpper W = Arc.positiveHalfPlane W := by
  ext q
  simp only [positiveUpper, Arc.positiveHalfPlane, Arc.PositiveLocus, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨q.property, h⟩, fun h => h.2⟩

#print axioms finite_sphere_end

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

