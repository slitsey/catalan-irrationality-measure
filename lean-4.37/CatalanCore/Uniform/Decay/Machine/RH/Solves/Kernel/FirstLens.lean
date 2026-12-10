module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.LensAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set
attribute [local instance] Classical.propDecidable

theorem reciprocal_root_power (z : ℂ) (g : ℤ) : Beta.z₁ z ^ (-g) = Beta.z₂ z ^ g := by
  have hi : Beta.z₁ z = (Beta.z₂ z)⁻¹ := by
    apply mul_right_cancel₀ (Beta.z₂_ne_zero z)
    rw [Beta.z₁_mul_z₂, inv_mul_cancel₀ (Beta.z₂_ne_zero z)]
  rw [hi, inv_zpow, zpow_neg, inv_inv]

/-- The first opening changes the second root displacement by at most a factor two. -/
theorem first_lens_displacement_bound (D : Lenses) (z k : ℂ) (g : ℤ) (hk : ‖k‖ ≤ 1) :
    ‖Beta.z₁ z ^ (-g) -
      (Beta.z₂ z ^ (2 * g) * (if z ∈ D.left then 1 else if z ∈ D.right then k else 0)) *
        Beta.z₂ z ^ (-g)‖ ≤ 2 * ‖Beta.z₂ z ^ g‖ := by
  let q : ℂ := if z ∈ D.left then 1 else if z ∈ D.right then k else 0
  have hq : ‖q‖ ≤ 1 := by
    dsimp [q]
    split_ifs <;> simp_all
  have he : (Beta.z₂ z ^ (2 * g) * q) * Beta.z₂ z ^ (-g) = Beta.z₂ z ^ g * q := by
    rw [mul_right_comm, ← zpow_add₀ (Beta.z₂_ne_zero z)]
    congr 1
    ring
  rw [reciprocal_root_power]
  change ‖Beta.z₂ z ^ g - (Beta.z₂ z ^ (2 * g) * q) * Beta.z₂ z ^ (-g)‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖Beta.z₂ z ^ g‖ + ‖Beta.z₂ z ^ g * q‖ := norm_sub_le _ _
    _ ≤ ‖Beta.z₂ z ^ g‖ + ‖Beta.z₂ z ^ g‖ := by
      rw [norm_mul]
      have hm : ‖Beta.z₂ z ^ g‖ * ‖q‖ ≤ ‖Beta.z₂ z ^ g‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hq (norm_nonneg (Beta.z₂ z ^ g))
      exact add_le_add le_rfl hm
    _ = _ := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof


