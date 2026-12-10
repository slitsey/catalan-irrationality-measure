module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootEndpoints
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ChebyshevDifference

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Set Metric Polynomial

theorem norm_branches_le (z : ℂ) : ‖z₁ z‖ ≤ 2 * ‖z‖ + 1 ∧ ‖z₂ z‖ ≤ 2 * ‖z‖ + 1 := by
  have hsbound : ‖sq z‖ ≤ ‖z‖ + 1 := by
    have hs := norm_sq_product z
    have h1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa only [norm_one] using norm_sub_le z (1 : ℂ)
    have h2 : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa only [norm_one] using norm_add_le z (1 : ℂ)
    have hh := mul_le_mul h1 h2 (norm_nonneg _) (by positivity : 0 ≤ ‖z‖ + 1)
    nlinarith [norm_nonneg (sq z), norm_nonneg z]
  constructor
  · exact (norm_sub_le z (sq z)).trans (by linarith)
  · exact (norm_add_le z (sq z)).trans (by linarith)

theorem polynomial_branches_bound (P : Polynomial ℂ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ z : ℂ, ‖z‖ ≤ 3 → ‖P.eval (z₁ z)‖ ≤ B ∧ ‖P.eval (z₂ z)‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 7).exists_bound_of_continuousOn P.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz
  obtain ⟨h1, h2⟩ := norm_branches_le z
  constructor
  · apply (hB _ ?_).trans (le_max_left _ _)
    simpa only [mem_closedBall, dist_zero_right] using (show ‖z₁ z‖ ≤ 7 by linarith)
  · apply (hB _ ?_).trans (le_max_left _ _)
    simpa only [mem_closedBall, dist_zero_right] using (show ‖z₂ z‖ ≤ 7 by linarith)

theorem z₂_injective : Function.Injective z₂ := by
  intro z w h
  have h1 : z₁ z = z₁ w := by
    apply mul_right_cancel₀ (z₂_ne_zero z)
    calc
      z₁ z * z₂ z = 1 := z₁_mul_z₂ z
      _ = z₁ w * z₂ z := by rw [h, z₁_mul_z₂]
  have hz := z₁_add_z₂ z
  have hw := z₁_add_z₂ w
  rw [h, h1] at hz
  linear_combination (hw - hz) / 2

theorem polynomial_eq_zero_of_branch_zero (P : Polynomial ℂ)
    (hP : ∀ z : ℂ, z.im ≠ 0 → P.eval (z₂ z) = 0) : P = 0 := by
  let f : ℝ → ℂ := fun a => z₂ ((a : ℂ) + Complex.I)
  have hf : Function.Injective f := by
    intro a b h
    have hh := z₂_injective h
    have hre := congrArg Complex.re hh
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] using hre
  apply P.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hf).mono
  rintro z ⟨a, rfl⟩
  exact hP _ (by simp)

#print axioms polynomial_eq_zero_of_branch_zero
#print axioms polynomial_branches_bound

end CatalanCore.Uniform.Decay.Machine.RH.Beta
