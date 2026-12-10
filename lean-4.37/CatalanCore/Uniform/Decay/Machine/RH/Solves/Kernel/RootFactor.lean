module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set

theorem continuous_sq_norm : Continuous (fun z => ‖Beta.sq z‖) := by
  have he (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
    convert Complex.norm_cpow_real w (1 / 2 : ℝ) using 1 <;> norm_num
  simp_rw [Beta.sq, norm_mul, he]
  exact (((continuous_id.sub continuous_const).norm).rpow_const (fun _ => Or.inr (by norm_num))).mul
    (((continuous_id.add continuous_const).norm).rpow_const (fun _ => Or.inr (by norm_num)))

theorem compact_sq_norm_bound {K : Set ℂ} (hK : IsCompact K) :
    ∃ B > (0 : ℝ), ∀ z ∈ K, ‖Beta.sq z‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_sq_norm.continuousOn
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro z hz
  have hh := hB z hz
  simpa only [Real.norm_eq_abs, abs_norm] using hh.trans (by linarith [le_abs_self B])

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
