module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.End
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- The image filter of a continuous finite interval has connected tails. -/
theorem connected_tails_finite {X : Type*} [TopologicalSpace X] (f : ℝ → X)
    {B : ℝ} (hB : 0 < B) (hf : ContinuousOn f (Ioo 0 B)) :
    ∀ s ∈ Filter.map f (𝓝[<] B),
      ∃ t ∈ Filter.map f (𝓝[<] B), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha, hsub⟩ := (nhdsLT_basis B).mem_iff.mp hs
  let a' := max a 0
  have ha' : a' < B := max_lt ha hB
  refine ⟨f '' Ioo a' B, ?_, ?_, ?_⟩
  · apply (nhdsLT_basis B).mem_iff.mpr
    exact ⟨a', ha', fun x hx => ⟨x, hx, rfl⟩⟩
  · rintro y ⟨x, hx, rfl⟩
    exact hsub ⟨(le_max_left a 0).trans_lt hx.1, hx.2⟩
  · exact isPreconnected_Ioo.image f (hf.mono (Ioo_subset_Ioo (le_max_right a 0) le_rfl))

/-- The image filter of a continuous positive ray has connected tails. -/
theorem connected_tails_infinite {X : Type*} [TopologicalSpace X] (f : ℝ → X)
    (hf : ContinuousOn f (Ioi 0)) :
    ∀ s ∈ Filter.map f atTop,
      ∃ t ∈ Filter.map f atTop, t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp hs
  let a' := max a 0
  refine ⟨f '' Ioi a', ?_, ?_, ?_⟩
  · apply Filter.mem_map.mpr
    filter_upwards [eventually_gt_atTop a'] with x hx
    exact ⟨x, hx, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    exact ha x ((le_max_left a 0).trans hx.le)
  · exact isPreconnected_Ioi.image f (hf.mono (Ioi_subset_Ioi (le_max_right a 0)))

#print axioms connected_tails_finite
#print axioms connected_tails_infinite

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


