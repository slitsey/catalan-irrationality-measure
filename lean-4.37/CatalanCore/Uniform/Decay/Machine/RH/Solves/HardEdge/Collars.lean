module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Set Metric

/-- A band collar keeps the unopened upper region away from that real point. -/
theorem collar_excludes_unopened_closure {U : Set ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hcollar : ball x r ∩ {z : ℂ | 0 < z.im} ⊆ U) :
    x ∉ closure {z : ℂ | 0 < z.im ∧ z ∉ U} := by
  have hsub : {z : ℂ | 0 < z.im ∧ z ∉ U} ⊆ (ball x r)ᶜ := by
    intro z hz hball
    exact hz.2 (hcollar ⟨hball, hz.1⟩)
  intro hx
  exact (closure_minimal hsub isOpen_ball.isClosed_compl hx) (mem_ball_self hr)

/-- Compactness makes a positive phase uniformly positive on the unopened upper region. -/
theorem unopened_phase_margin {K U : Set ℂ} (hK : IsCompact K) {ψ : ℂ → ℝ}
    (hψ : ContinuousOn ψ K)
    (hpos : ∀ z ∈ K ∩ closure {w : ℂ | 0 < w.im ∧ w ∉ U}, 0 < ψ z) :
    ∃ c > (0 : ℝ), ∀ z ∈ K, 0 < z.im → z ∉ U → c ≤ ψ z := by
  obtain ⟨c, hc, hb⟩ := (hK.inter_right isClosed_closure).exists_forall_le'
    (hψ.mono inter_subset_left) hpos
  refine ⟨c, hc, ?_⟩
  intro z hz him hout
  exact hb z ⟨hz, subset_closure ⟨him, hout⟩⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
