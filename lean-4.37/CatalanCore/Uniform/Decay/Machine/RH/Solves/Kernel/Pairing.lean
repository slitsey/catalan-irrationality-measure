module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Transfer
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Matrix
open scoped Matrix.Norms.Operator

/-- The sup norm controls the four-dimensional scalar pairing. -/
theorem norm_dotProduct_le_four (v w : Fin 4 → ℂ) : ‖v ⬝ᵥ w‖ ≤ 4 * ‖v‖ * ‖w‖ := by
  calc
    _ ≤ ∑ i : Fin 4, ‖v i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- The normalized transfer is bounded between an outgoing row and incoming column. -/
theorem transfer_pairing_bound (v w : Fin 4 → ℂ) (Z W : Mat) {B : ℝ}
    (hB : 0 ≤ B) (hZ : ‖Z⁻¹‖ ≤ B) (hW : ‖W‖ ≤ B) :
    ‖v ⬝ᵥ ((Z⁻¹ * W) *ᵥ w)‖ ≤ 4 * ‖v‖ * B ^ 2 * ‖w‖ := by
  calc
    _ ≤ 4 * ‖v‖ * ‖(Z⁻¹ * W) *ᵥ w‖ := norm_dotProduct_le_four _ _
    _ ≤ 4 * ‖v‖ * (‖Z⁻¹ * W‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (by positivity)
    _ ≤ 4 * ‖v‖ * (B ^ 2 * ‖w‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (normalized_transfer_bound Z W hZ hW hB) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The solution formula is a matrix transfer applied to a two-entry displacement vector. -/
theorem kernel_numerator_transfer {p : Beta.Tuple} (hp : p.Adm) {t k : ℂ} {Y : ℂ → Mat}
    (hY : Beta.IsSol p t k Y) (hD : Beta.D p t k ≠ 0) {ξ η : ℂ}
    (hξ : ξ.im ≠ 0) (hη : η.im ≠ 0) :
    (η - ξ) * Beta.kernel p t k ξ η = (4 * Real.pi * Complex.I)⁻¹ *
      (((Y ξ)⁻¹ * Y η) *ᵥ ![Beta.z₂ η ^ (-p.g), Beta.z₁ η ^ (-p.g), 0, 0]) 3 := by
  rw [Beta.kernel_eq hp hY hD hξ hη]
  congr 1
  rw [← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The normalized transfer pairing separates the outgoing row and incoming column. -/
theorem normalized_transfer_pairing (A X Y L R O Q : Mat) (d : Fin 4 → ℂ)
    (hA : IsUnit A) (hL : IsUnit L) (hR : IsUnit R) (hO : IsUnit O) (hQ : IsUnit Q) :
    ((X⁻¹ * Y) *ᵥ d) 3 = (L * O⁻¹) 3 ⬝ᵥ
      (((A * X * L * O⁻¹)⁻¹ * (A * Y * R * Q⁻¹)) *ᵥ ((Q * R⁻¹) *ᵥ d)) := by
  rw [normalized_transfer A X Y L R O Q hA hL hR hO hQ]
  have he : L * O⁻¹ * (A * X * L * O⁻¹)⁻¹ * (A * Y * R * Q⁻¹) * Q * R⁻¹ =
      (L * O⁻¹) * ((A * X * L * O⁻¹)⁻¹ * (A * Y * R * Q⁻¹)) * (Q * R⁻¹) := by noncomm_ring
  rw [he, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl
end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

