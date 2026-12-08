module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Sphere
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

@[simp] theorem comap_sphereEmbed_coe (z : ℂ) :
    Filter.comap sphereEmbed (𝓝 (z : OnePoint ℂ)) = Filter.comap (Subtype.val : Upper → ℂ) (𝓝 z) := by
  change Filter.comap (((↑) : ℂ → OnePoint ℂ) ∘ (Subtype.val : Upper → ℂ)) _ = _
  rw [← Filter.comap_comap, OnePoint.comap_coe_nhds]

@[simp] theorem comap_sphereEmbed_infty :
    Filter.comap sphereEmbed (𝓝 (OnePoint.infty : OnePoint ℂ)) =
      Filter.comap (Subtype.val : Upper → ℂ) (cocompact ℂ) := by
  change Filter.comap (((↑) : ℂ → OnePoint ℂ) ∘ (Subtype.val : Upper → ℂ)) _ = _
  rw [← Filter.comap_comap, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact]

/-- Infinity is zero in the deck coordinate, including unrestricted upper approaches. -/
theorem deck_tendsto_sphere_infty : Tendsto (fun q : Upper => deck q.val)
    (Filter.comap sphereEmbed (𝓝 (OnePoint.infty : OnePoint ℂ))) (𝓝 (0 : ℂ)) := by
  rw [comap_sphereEmbed_infty]
  have hd : Tendsto deck (cocompact ℂ) (𝓝 (0 : ℂ)) := by
    change Tendsto (fun z : ℂ => -z⁻¹) (cocompact ℂ) (𝓝 (0 : ℂ))
    simpa only [Metric.cobounded_eq_cocompact, neg_zero] using
      (tendsto_inv₀_cobounded (α := ℂ)).neg
  exact hd.comp tendsto_comap

#print axioms comap_sphereEmbed_infty
#print axioms deck_tendsto_sphere_infty

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

