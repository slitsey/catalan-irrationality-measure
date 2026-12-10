module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Matrix
open scoped Matrix.Norms.Operator

theorem eventually_norm_le_of_continuousAt {f : ℂ → Fin 4 → ℂ} {p : ℂ} (hf : ContinuousAt f p) :
    ∃ A > (0 : ℝ), ∀ᶠ z in 𝓝 p, ‖f z‖ ≤ A := by
  refine ⟨‖f p‖ + 1, by positivity, ?_⟩
  exact (hf.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖f p‖))).mono (fun _ hz => hz.le)

theorem row_component_le (v : Fin 4 → ℂ) (M : Mat) (a : Fin 4) (H q : ℝ) (B : Fin 4 → ℝ)
    (hH : 0 ≤ H) (hv : ‖v‖ ≤ H) (hM : ∀ r, ‖M r a‖ ≤ B r * q) :
    ‖(v ᵥ* M) a‖ ≤ (H * ∑ r : Fin 4, B r) * q := by
  change ‖∑ r : Fin 4, v r * M r a‖ ≤ _
  calc
    _ ≤ ∑ r : Fin 4, ‖v r * M r a‖ := norm_sum_le _ _
    _ = ∑ r : Fin 4, ‖v r‖ * ‖M r a‖ := by simp only [norm_mul]
    _ ≤ ∑ r : Fin 4, H * (B r * q) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul ((norm_le_pi_norm v r).trans hv) (hM r) (norm_nonneg _) hH
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves

