module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- A filter with connected tails in a compact Hausdorff space cannot have a
finite non-singleton set of cluster points. -/
theorem finite_cluster_limit {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : Filter X) [NeBot F] (K : Set X) (hK : K.Finite)
    (hcluster : ∀ x, ClusterPt x F → x ∈ K)
    (hconnected : ∀ s ∈ F, ∃ t ∈ F, t ⊆ s ∧ IsPreconnected t) :
    ∃ x ∈ K, F ≤ 𝓝 x := by
  obtain ⟨x, hxuniv, hx⟩ := isCompact_univ.exists_clusterPt (f := F) (by simp)
  have hxK : x ∈ K := hcluster x hx
  have hFK : F ≤ 𝓝ˢ K := isCompact_univ.le_nhdsSet_of_clusterPt (by simp)
    (fun y _ hy => hcluster y hy)
  have huniq : ∀ y, ClusterPt y F → y = x := by
    intro y hy
    by_contra hyx
    have hyK : y ∈ K := hcluster y hy
    have hclosed : IsClosed (K \ {x}) := (hK.sdiff).isClosed
    have hnx : (K \ {x})ᶜ ∈ 𝓝 x := hclosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨C, hC, hCc, hsubC⟩ := exists_mem_nhds_isClosed_subset hnx
    let U := interior C
    let V := Cᶜ
    have hUo : IsOpen U := isOpen_interior
    have hVo : IsOpen V := hCc.isOpen_compl
    have hxU : x ∈ U := mem_interior_iff_mem_nhds.mpr hC
    have hyV : y ∈ V := by
      intro hyC
      exact hsubC hyC ⟨hyK, by simpa using hyx⟩
    have hUV : Disjoint U V := by
      apply Set.disjoint_left.mpr
      intro q hqU hqV
      exact hqV (interior_subset hqU)
    have hcover : K ⊆ U ∪ V := by
      intro q hq
      by_cases hqx : q = x
      · exact Or.inl (hqx ▸ hxU)
      · right
        intro hqC
        exact hsubC hqC ⟨hq, by simpa using hqx⟩
    obtain ⟨T, hTF, hTsub, hTc⟩ := hconnected (U ∪ V)
      (hFK ((hUo.union hVo).mem_nhdsSet.mpr hcover))
    rcases IsPreconnected.subset_or_subset hUo hVo hUV hTsub hTc with hTU | hTV
    · obtain ⟨q, hqV, hqT⟩ := clusterPt_iff_nonempty.mp hy (hVo.mem_nhds hyV) hTF
      exact Set.disjoint_left.mp hUV (hTU hqT) hqV
    · obtain ⟨q, hqU, hqT⟩ := clusterPt_iff_nonempty.mp hx (hUo.mem_nhds hxU) hTF
      exact Set.disjoint_left.mp hUV hqU (hTV hqT)
  refine ⟨x, hxK, isCompact_univ.le_nhds_of_unique_clusterPt (by simp) ?_⟩
  exact fun y _ hy => huniq y hy

#print axioms finite_cluster_limit

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

