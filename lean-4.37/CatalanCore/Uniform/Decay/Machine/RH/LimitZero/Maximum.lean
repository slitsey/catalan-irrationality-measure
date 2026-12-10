module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Subharmonic

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open InnerProductSpace MeasureTheory Metric Set Filter Topology

/-- The maximum principle remains valid when exceptional points have neighbourhoods
on which the function is already below the proposed bound. -/
theorem SubharmonicOn.le_of_le_frontier_of_eventually_le
    {u : ℂ → ℝ} {U S : Set ℂ} {m : ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hS : IsClosed S)
    (hu : SubharmonicOn u (U \ S)) (huc : ContinuousOn u (closure U \ S))
    (hs : ∀ p ∈ S, ∀ᶠ z in 𝓝 p, z ∈ closure U \ S → u z ≤ m)
    (hb : ∀ z ∈ frontier U \ S, u z ≤ m) :
    ∀ z ∈ closure U \ S, u z ≤ m := by
  let V := (U \ S) ∩ {z | m < u z}
  have hUS : IsOpen (U \ S) := hU.sdiff hS
  have hV : IsOpen V := hu.continuousOn.isOpen_inter_preimage hUS isOpen_Ioi
  have hVU : V ⊆ U := fun _ hz => hz.1.1
  have hcl : closure V ⊆ closure U \ S := by
    intro z hz
    refine ⟨closure_mono hVU hz, ?_⟩
    intro hzS
    have hn : ∀ᶠ y in 𝓝 z, y ∉ V := by
      filter_upwards [hs z hzS] with y hy
      intro hyV
      exact (hy ⟨subset_closure hyV.1.1, hyV.1.2⟩).not_gt hyV.2
    obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.mp hn
    obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.mp hz W hWo hzW
    exact hW hyW hyV
  have hbd : ∀ z ∈ frontier V, u z ≤ m := by
    intro z hz
    have hzcl := hcl (frontier_subset_closure hz)
    by_cases hzU : z ∈ U
    · by_contra! hlt
      have hzV : z ∈ V := ⟨⟨hzU, hzcl.2⟩, hlt⟩
      rw [hV.frontier_eq] at hz
      exact hz.2 hzV
    · exact hb z ⟨hU.frontier_eq ▸ ⟨hzcl.1, hzU⟩, hzcl.2⟩
  intro z hz
  by_contra! hlt
  have hzU : z ∈ U := by
    by_contra hn
    exact (hb z ⟨hU.frontier_eq ▸ ⟨hz.1, hn⟩, hz.2⟩).not_gt hlt
  have hzV : z ∈ V := ⟨⟨hzU, hz.2⟩, hlt⟩
  have hcmp := (hu.mono inter_subset_left).le_of_le_frontier hV
    (hUb.subset hVU) (huc.mono hcl) (fun _ _ => harmonicAt_const m)
    continuousOn_const hbd z (subset_closure hzV)
  exact hcmp.not_gt hlt

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

