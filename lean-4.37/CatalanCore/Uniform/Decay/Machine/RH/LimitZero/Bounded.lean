module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Extension

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open InnerProductSpace MeasureTheory Metric Set Filter Topology Bornology

/-- Local upper bounds and an upper bound at infinity give a global upper bound. -/
theorem bounded_of_locally_bounded_of_bounded_at_infty (s : Set ℂ) (u : ℂ → ℝ)
    (hloc : ∀ x : ℂ, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, y ∈ s → u y ≤ C)
    (hinfty : ∃ C : ℝ, ∀ᶠ y in cobounded ℂ, y ∈ s → u y ≤ C) :
    ∃ C : ℝ, ∀ y ∈ s, u y ≤ C := by
  classical
  obtain ⟨C, hC⟩ := hinfty
  choose c hc using hloc
  let T := {y : ℂ | y ∈ s ∧ C < u y}
  have hT : Bornology.IsBounded T := by
    rw [Bornology.isBounded_def]
    filter_upwards [hC] with y hy
    intro hyT
    exact (hy hyT.1).not_gt hyT.2
  obtain ⟨t, _, ht⟩ := hT.isCompact_closure.elim_nhds_subcover
    (fun x => {y | y ∈ s → u y ≤ c x}) (fun x _ => hc x)
  let M := max C 0 + ∑ x ∈ t, max (c x) 0
  have hsum0 : 0 ≤ ∑ x ∈ t, max (c x) 0 := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hCM : C ≤ M := by dsimp [M]; linarith [le_max_left C 0]
  refine ⟨M, fun y hys => ?_⟩
  by_cases hy : C < u y
  · obtain ⟨x, hxt, hxy⟩ := mem_iUnion₂.mp (ht (subset_closure (show y ∈ T from ⟨hys, hy⟩)))
    have hcx : c x ≤ ∑ z ∈ t, max (c z) 0 :=
      (le_max_left _ _).trans (Finset.single_le_sum (fun _ _ => le_max_right _ _) hxt)
    have hmax0 : 0 ≤ max C 0 := le_max_right _ _
    have hux : u y ≤ c x := hxy hys
    dsimp [M]
    linarith
  · exact (le_of_not_gt hy).trans hCM

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

