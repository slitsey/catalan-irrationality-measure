module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Weighted
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.WeightComparison

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Metric

/-- A two-point exponential numerator estimate loses any prescribed positive rate at the diagonal. -/
theorem exponential_kernel_of_numerator {K U : Set ℂ} (hU : IsCompact U) (hKU : K ⊆ U)
    {a b : ℂ → ℝ} (hb : ContinuousOn b U) {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε)
    (hballs : ∀ ξ ∈ K, ball ξ R₀ ⊆ U) :
    ∃ R > (0 : ℝ), ∀ j : ℕ, ∀ f : ℂ → ℂ → ℂ, ∀ A : ℝ, 0 ≤ A →
      (∀ ξ ∈ K, DifferentiableOn ℂ (f ξ) (ball ξ R₀)) →
      (∀ ξ ∈ K, ∀ η ∈ U, ‖(η - ξ) * f ξ η‖ ≤ A * Real.exp (a ξ * j) * Real.exp (b η * j)) →
      ∀ ξ ∈ K, ∀ η ∈ K,
        ‖f ξ η‖ ≤ (A / R) * Real.exp (ε * j) * Real.exp (a ξ * j) * Real.exp (b η * j) := by
  obtain ⟨R₁, hR₁, hcompare⟩ := exponential_weight_comparison hU hb hε
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hR0 : R ≤ R₀ := min_le_left _ _
  have hR1 : R ≤ R₁ := min_le_right _ _
  refine ⟨R, hR, ?_⟩
  intro j f A hA hf hnum ξ hξ η hη
  have hT : 1 ≤ Real.exp (ε * j) := by
    rw [Real.one_le_exp_iff]
    positivity
  have hh := kernel_bound_of_numerator hR hT hA
    (fun _ _ => (Real.exp_pos _).le) (fun _ _ => (Real.exp_pos _).le) hKU
    (fun x hx => (ball_subset_ball hR0).trans (hballs x hx))
    (fun x hx => (hf x hx).mono (ball_subset_ball hR0)) hnum
    (fun x hx y hy w hw => hcompare j x (hKU hx) y (hKU hy.1) w
      (hballs x hx (ball_subset_ball hR0 hw))
      (by exact lt_of_lt_of_le (by simpa [dist_comm] using hy.2) hR1)
      (lt_of_lt_of_le hw hR1)) ξ hξ η hη
  convert hh using 1 <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
