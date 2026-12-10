module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Filter Topology Set Metric

theorem compact_parameter_uniform {α β R : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace R]
    {S : Set α} {K : Set β} {F : α × β → R}
    (hS : IsCompact S) (hK : IsCompact K) (hF : ContinuousOn F (S ×ˢ K))
    {p : α} (hp : p ∈ S) :
    TendstoUniformlyOn (fun q z => F (q,z)) (fun z => F (p,z)) (𝓝[S] p) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((hS.prod hK).uniformContinuousOn_of_continuous hF) ε hε
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds p hδ)] with q hq hdist
  intro z hz
  apply hu (p,z) ⟨hp,hz⟩ (q,z) ⟨hq,hz⟩
  simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg),mem_ball,dist_comm] using hdist

theorem compact_parameter_norm_bound {α β R : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [NormedAddCommGroup R]
    {S : Set α} {K : Set β} {F : α × β → R}
    (hS : IsCompact S) (hK : IsCompact K) (hF : ContinuousOn F (S ×ˢ K)) :
    ∃ B ≥ 0, ∀ p ∈ S, ∀ z ∈ K, ‖F (p,z)‖ ≤ B := by
  obtain ⟨B,hB⟩ := (hS.prod hK).exists_bound_of_continuousOn hF
  exact ⟨max B 0,le_max_right _ _,fun p hp z hz => (hB (p,z) ⟨hp,hz⟩).trans (le_max_left _ _)⟩

theorem uniform_piecewise {ι α R : Type*} [PseudoMetricSpace R] {l : Filter ι}
    {K : Set α} {p : α → Prop} [DecidablePred p]
    {F G : ι → α → R} {f g : α → R}
    (hF : TendstoUniformlyOn F f l {z ∈ K | p z})
    (hG : TendstoUniformlyOn G g l {z ∈ K | ¬p z}) :
    TendstoUniformlyOn (fun j z => if p z then F j z else G j z)
      (fun z => if p z then f z else g z) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF ε hε,
    Metric.tendstoUniformlyOn_iff.mp hG ε hε] with j hjF hjG z hz
  by_cases hp : p z
  · simpa only [if_pos hp] using hjF z ⟨hz,hp⟩
  · simpa only [if_neg hp] using hjG z ⟨hz,hp⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

