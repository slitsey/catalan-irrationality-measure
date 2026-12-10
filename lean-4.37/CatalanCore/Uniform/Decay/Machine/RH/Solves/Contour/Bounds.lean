module
public import Mathlib
@[expose] public section
set_option autoImplicit false
open Set Filter Topology
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- A strict continuous sign on a compact set has one fixed negative margin. -/
theorem uniform_negative {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) (hneg : ∀ x ∈ K, f x < 0) :
    ∃ c > (0 : ℝ), ∀ x ∈ K, f x ≤ -c := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1,zero_lt_one,by simp [he]⟩
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne hf
  refine ⟨-f x,neg_pos.mpr (hneg x hx),?_⟩
  intro y hy
  simpa using hmax hy

/-- Finitely many continuous offset factors share one compact bound. -/
theorem finite_bound {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {K : Set α} (hK : IsCompact K) (f : ι → α → ℂ) (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ A > (0 : ℝ), ∀ i x, x ∈ K → ‖f i x‖ ≤ A := by
  classical
  choose B hB using fun i => hK.exists_bound_of_continuousOn (hf i)
  let S : ℝ := ∑ i : ι, max (B i) 0
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => le_max_right _ _)
  refine ⟨1+S,by linarith,?_⟩
  intro i x hx
  have hi : max (B i) 0 ≤ S :=
    Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  exact (hB i x hx).trans ((le_max_left _ _).trans (hi.trans (by linarith)))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
