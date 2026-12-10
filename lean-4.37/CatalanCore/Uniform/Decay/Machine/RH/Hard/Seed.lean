module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

/-- A fixed polynomial is bounded on the closed unit polydisc. -/
theorem seed_bound (p : MvPolynomial (Fin 3) ℂ) :
    ∃ C > (0 : ℝ), ∀ xs : Fin 3 → ℂ, (∀ i, ‖xs i‖ ≤ 1) →
      ‖MvPolynomial.eval xs p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 3 → ℂ) 1).exists_bound_of_continuousOn
    p.continuous_eval.continuousOn
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro xs hxs
  apply (hC xs ?_).trans
  · exact (le_abs_self C).trans (by linarith)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr hxs

end CatalanCore.Uniform.Decay.Machine.RH.Hard
