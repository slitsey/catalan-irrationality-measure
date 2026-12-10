module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BranchBounds

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex

theorem norm_zpow_bound {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) (hi : ‖z⁻¹‖ ≤ B) (n : ℤ) :
    ‖z ^ n‖ ≤ B ^ n.natAbs := by
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_coe, zpow_natCast, norm_pow, Int.natAbs_natCast] using
      pow_le_pow_left₀ (norm_nonneg z) hz n
  | negSucc n =>
    simpa only [zpow_negSucc, norm_inv, norm_pow, inv_pow, Int.natAbs_negSucc] using
      pow_le_pow_left₀ (norm_nonneg z⁻¹) hi (n + 1)

/-- Both branches bound every fixed integer power of the physical Joukowski root. -/
theorem norm_z₂_zpow_bound (z : ℂ) (n : ℤ) :
    ‖Beta.z₂ z ^ n‖ ≤ (2 * ‖z‖ + 1) ^ n.natAbs := by
  have he : (Beta.z₂ z)⁻¹ = Beta.z₁ z :=
    inv_eq_of_mul_eq_one_left (Beta.z₁_mul_z₂ z)
  exact norm_zpow_bound (Beta.norm_branches_le z).2 (by rw [he]; exact (Beta.norm_branches_le z).1) n

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
