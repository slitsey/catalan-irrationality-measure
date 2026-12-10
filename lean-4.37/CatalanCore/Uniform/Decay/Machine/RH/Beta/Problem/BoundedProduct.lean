module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology

theorem tendsto_mul_zero_of_norm_bound {α : Type*} {l : Filter α} {f g : α → ℂ}
    (hg : Tendsto g l (𝓝 0)) {C : ℝ} (hf : ∀ᶠ x in l, ‖f x‖ ≤ C) :
    Tendsto (fun x => g x * f x) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun x => ‖g x‖ * max C 0) l (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hg.norm.mul_const (max C 0)
  apply squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg _)) _ ht
  filter_upwards [hf] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (norm_nonneg _)

#print axioms tendsto_mul_zero_of_norm_bound

end CatalanCore.Uniform.Decay.Machine.RH.Beta
