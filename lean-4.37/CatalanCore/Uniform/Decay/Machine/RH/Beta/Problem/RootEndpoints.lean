module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology

theorem norm_sq_squared (z : ℂ) : ‖sq z‖ ^ 2 = ‖z ^ 2 - 1‖ := by
  rw [← norm_pow, sq_squared]

theorem norm_sq_eq_sqrt (z : ℂ) : ‖sq z‖ = Real.sqrt ‖z ^ 2 - 1‖ := by
  rw [← norm_sq_squared, Real.sqrt_sq (norm_nonneg _)]

theorem norm_sq_product (z : ℂ) : ‖sq z‖ ^ 2 = ‖z - 1‖ * ‖z + 1‖ := by
  rw [norm_sq_squared, show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, norm_mul]

theorem tendsto_sq_endpoint {a : ℂ} (ha : a ^ 2 = 1) :
    Tendsto sq (𝓝 a) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun z : ℂ => Real.sqrt ‖z ^ 2 - 1‖) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => Real.sqrt ‖z ^ 2 - 1‖) := by fun_prop
    simpa only [ha, sub_self, norm_zero, Real.sqrt_zero] using hc.tendsto a
  simpa only [norm_sq_eq_sqrt] using ht

theorem tendsto_z₁_endpoint {a : ℂ} (ha : a ^ 2 = 1) : Tendsto z₁ (𝓝 a) (𝓝 a) := by
  change Tendsto (fun z : ℂ => z - sq z) (𝓝 a) (𝓝 a)
  simpa only [id_eq, sub_zero] using tendsto_id.sub (tendsto_sq_endpoint ha)

theorem tendsto_z₂_endpoint {a : ℂ} (ha : a ^ 2 = 1) : Tendsto z₂ (𝓝 a) (𝓝 a) := by
  change Tendsto (fun z : ℂ => z + sq z) (𝓝 a) (𝓝 a)
  simpa only [id_eq, add_zero] using tendsto_id.add (tendsto_sq_endpoint ha)

#print axioms tendsto_sq_endpoint

end CatalanCore.Uniform.Decay.Machine.RH.Beta
