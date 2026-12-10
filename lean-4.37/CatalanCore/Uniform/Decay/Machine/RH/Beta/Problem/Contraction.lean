module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Algebra

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Set

/-- A weighted strict contraction on a compact set has only the zero fixed point. -/
theorem eq_zero_of_weighted_contraction {s : Set ℂ} (hs : IsCompact s)
    (hne : s.Nonempty) {u : ℂ → ℂ} (hu : ContinuousOn u s)
    {β : ℂ → ℝ} (hβ : ContinuousOn β s) (hβpos : ∀ z ∈ s, 0 < β z)
    {r : ℝ} (hr : r < 1)
    (h : ∀ M : ℝ, 0 ≤ M → (∀ z ∈ s, ‖u z‖ ≤ M * β z) →
      ∀ z ∈ s, ‖u z‖ ≤ r * M * β z) : ∀ z ∈ s, u z = 0 := by
  have hc : ContinuousOn (fun z => ‖u z‖ / β z) s :=
    hu.norm.div hβ (fun z hz => ne_of_gt (hβpos z hz))
  obtain ⟨a, ha, hmax⟩ := hs.exists_isMaxOn hne hc
  let M := ‖u a‖ / β a
  have hM : 0 ≤ M := div_nonneg (norm_nonneg _) (hβpos a ha).le
  have hbound : ∀ z ∈ s, ‖u z‖ ≤ M * β z := by
    intro z hz
    exact (div_le_iff₀ (hβpos z hz)).mp (hmax hz)
  have hsmall := h M hM hbound a ha
  have heq : M * β a = ‖u a‖ := div_mul_cancel₀ _ (ne_of_gt (hβpos a ha))
  have hMr : M ≤ r * M := by
    apply (mul_le_mul_iff_left₀ (hβpos a ha)).mp
    nlinarith
  have hM0 : M = 0 := by nlinarith
  intro z hz
  apply norm_eq_zero.mp
  have hb := hbound z hz
  rw [hM0, zero_mul] at hb
  exact le_antisymm hb (norm_nonneg _)

theorem isCompact_loop {γ : ℝ → ℂ} (hγ : Continuous γ) : IsCompact (loop γ) := by
  exact (isCompact_Icc.image hγ).union
    ((isCompact_Icc.image hγ).image (by fun_prop))

theorem loop_nonempty (γ : ℝ → ℂ) : (loop γ).Nonempty := by
  exact ⟨γ 0, Or.inl ⟨0, by simp, rfl⟩⟩

#print axioms eq_zero_of_weighted_contraction
#print axioms isCompact_loop
#print axioms loop_nonempty

end CatalanCore.Uniform.Decay.Machine.RH.Beta
