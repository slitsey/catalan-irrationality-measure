module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.GlobalBounds

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Matrix
open scoped Matrix.Norms.Operator

/-- The common left normalization cancels in the two-point kernel. -/
theorem normalized_transfer (A X Y L R O Q : Mat)
    (hA : IsUnit A) (hL : IsUnit L) (hR : IsUnit R) (hO : IsUnit O) (hQ : IsUnit Q) :
    X⁻¹ * Y = L * O⁻¹ * (A * X * L * O⁻¹)⁻¹ * (A * Y * R * Q⁻¹) * Q * R⁻¹ := by
  have ha := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hl := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hr := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have ho := (Matrix.isUnit_iff_isUnit_det O).mp hO
  have hq := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  symm
  simp only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ho]
  calc
    _ = L * (O⁻¹ * O) * L⁻¹ * X⁻¹ * (A⁻¹ * A) * Y * R * (Q⁻¹ * Q) * R⁻¹ := by noncomm_ring
    _ = X⁻¹ * Y := by
      rw [Matrix.nonsing_inv_mul _ ho, Matrix.nonsing_inv_mul _ ha, Matrix.nonsing_inv_mul _ hq]
      simp only [Matrix.mul_one]
      rw [Matrix.mul_nonsing_inv _ hl, Matrix.one_mul, Matrix.mul_nonsing_inv_cancel_right R (X⁻¹ * Y) hr]

/-- In normalized coordinates the transfer matrix has a uniform quadratic bound. -/
theorem normalized_transfer_bound (Z W : Mat) {B : ℝ} (hZ : ‖Z⁻¹‖ ≤ B) (hW : ‖W‖ ≤ B)
    (hB : 0 ≤ B) : ‖Z⁻¹ * W‖ ≤ B ^ 2 := by
  exact (norm_mul_le _ _).trans (by nlinarith [mul_le_mul hZ hW (norm_nonneg W) hB])

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof


