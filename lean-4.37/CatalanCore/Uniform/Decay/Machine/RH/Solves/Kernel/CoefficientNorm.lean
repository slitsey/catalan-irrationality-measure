module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.PhysicalWeights

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric

theorem nominal_rawRowWeight_norm (P : Parameters) (j : ℕ) {t z : ℂ} (ht : ‖t‖ = 1)
    (h0 : z ≠ 0) (h1 : z ≠ 1) (right : Bool) :
    ‖rawRowWeight (Beta.nominal P j) t right z‖ =
      (Real.pi * (if right then 1 / 2 else 1)) * Real.exp (rowWeightRate P z * j) / ‖Beta.sq z‖ := by
  unfold rawRowWeight
  rw [norm_div, norm_mul, norm_mul, row_monomial_norm P j h0 h1]
  cases right <;> simp [norm_mul, norm_neg, norm_div, ht, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos] <;> ring

theorem nominal_inverse_rawRowWeight_norm (P : Parameters) (j : ℕ) {t z : ℂ} (ht : ‖t‖ = 1)
    (h0 : z ≠ 0) (h1 : z ≠ 1) (right : Bool) :
    ‖(rawRowWeight (Beta.nominal P j) t right z)⁻¹‖ =
      ((if right then 2 else 1) / Real.pi) * ‖Beta.sq z‖ * Real.exp (-(rowWeightRate P z * j)) := by
  rw [norm_inv, nominal_rawRowWeight_norm P j ht h0 h1, inv_div, Real.exp_neg]
  cases right <;> norm_num <;> field_simp [Real.pi_ne_zero, Real.exp_ne_zero] <;> ring

theorem nominal_inverse_columnWeight_norm (P : Parameters) (j : ℕ) {z : ℂ}
    (h0 : z ≠ 0) (h1 : z ≠ 1) :
    let p := Beta.nominal P j
    ‖(z ^ p.b * (1 - z) ^ p.q)⁻¹‖ = Real.exp (-(columnWeightRate P z * j)) := by
  dsimp
  rw [norm_inv, column_monomial_norm P j h0 h1, Real.exp_neg]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

