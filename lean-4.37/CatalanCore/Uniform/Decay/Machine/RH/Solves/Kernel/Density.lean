module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Rates
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology CatalanMeasure.Parametric

theorem norm_zpow_exp {z : ℂ} (hz : z ≠ 0) (a : ℤ) :
    ‖z ^ a‖ = Real.exp (Real.log ‖z‖ * (a : ℝ)) := by
  rw [norm_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

/-- The density has its exact nominal exponential and a fixed algebraic factor. -/
theorem nominal_density_norm (P : Parameters) (j : ℕ) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ‖Beta.density (Beta.nominal P j) z‖ =
      Real.exp (densityRate (P := P) z * j) * ‖(1 - z ^ 2) ^ (-1 / 2 : ℂ)‖ := by
  unfold Beta.density
  rw [norm_mul, norm_mul, norm_zpow_exp (sub_ne_zero.mpr (Ne.symm h1)), norm_zpow_exp h0,
    ← Real.exp_add]
  congr 2
  simp only [densityRate, Beta.nominal, Parameters.h, Parameters.q, Parameters.C,
    Parameters.L, Parameters.n, Parameters.b, Parameters.g]
  push_cast
  ring

/-- Multiplying the two kernel weights by the density gives the height rate. -/
theorem weighted_density (P : Parameters) (C : Curve P) (j : ℕ) {z : ℂ}
    (h0 : z ≠ 0) (h1 : z ≠ 1) :
    Real.exp (rowRate C z * j) * Real.exp (columnRate C z * j) *
      ‖Beta.density (Beta.nominal P j) z‖ =
      Real.exp (C.height (upperProjection z) * j) * ‖(1 - z ^ 2) ^ (-1 / 2 : ℂ)‖ := by
  rw [nominal_density_norm P j h0 h1, ← mul_assoc, diagonal_exponential]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
