module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Model

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Set Metric Complex

theorem analytic_lipschitz_half_ball {f : ℂ → ℂ} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) (2 * T)))
    (hbound : ∀ z ∈ ball (0 : ℂ) (2 * T), ‖f z‖ ≤ M) :
    LipschitzOnWith ⟨M / T, div_nonneg hM hT.le⟩ f (ball (0 : ℂ) T) := by
  have hsub (z : ℂ) (hz : z ∈ ball (0 : ℂ) T) : closedBall z T ⊆ ball (0 : ℂ) (2 * T) := by
    intro w hw
    have hzN : ‖z‖ < T := by simpa only [mem_ball, dist_zero_right] using hz
    have hwN : ‖w - z‖ ≤ T := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have ht : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - z) z
    simpa only [mem_ball, dist_zero_right] using (show ‖w‖ < 2 * T by linarith)
  apply (convex_ball (0 : ℂ) T).lipschitzOnWith_of_nnNorm_deriv_le
  · intro z hz
    exact (hf z (ball_subset_ball (by linarith : T ≤ 2 * T) hz)).differentiableAt
  · intro z hz
    have hd : ‖deriv f z‖ ≤ M / T := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hT
      (hf.differentiableOn.diffContOnCl_ball (hsub z hz))
      (fun w hw => hbound w (hsub z hz (sphere_subset_closedBall hw)))
    exact_mod_cast hd

#print axioms analytic_lipschitz_half_ball

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
