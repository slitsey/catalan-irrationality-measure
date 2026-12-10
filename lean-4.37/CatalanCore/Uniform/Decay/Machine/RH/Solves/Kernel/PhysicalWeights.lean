module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Density
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.BandDerivatives
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric

noncomputable def rowWeightRate (P : Parameters) (z : ℂ) : ℝ :=
  (P.h0 : ℝ) * Real.log ‖1 - 1 / z‖ -
    ((P.n0 : ℝ) + P.b0 + P.q0 + P.g0) * Real.log ‖z‖ -
    (P.g0 : ℝ) * Real.log ‖Beta.z₂ z‖

noncomputable def columnWeightRate (P : Parameters) (z : ℂ) : ℝ :=
  (P.b0 : ℝ) * Real.log ‖z‖ + (P.q0 : ℝ) * Real.log ‖1 - z‖

theorem row_monomial_norm (P : Parameters) (j : ℕ) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    let p := Beta.nominal P j
    ‖(1 - 1 / z) ^ p.h * z ^ (-p.C) * Beta.z₂ z ^ (-p.g)‖ =
      Real.exp (rowWeightRate P z * j) := by
  have hphi : 1 - 1 / z ≠ 0 := by
    intro hh
    apply h1
    field_simp [h0] at hh
    linear_combination hh
  dsimp
  rw [norm_mul, norm_mul, norm_zpow_exp hphi, norm_zpow_exp h0,
    norm_zpow_exp (Beta.z₂_ne_zero z), ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [rowWeightRate, Beta.nominal, Parameters.h, Parameters.C, Parameters.L,
    Parameters.n, Parameters.b, Parameters.q, Parameters.g]
  push_cast
  ring

theorem column_monomial_norm (P : Parameters) (j : ℕ) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    let p := Beta.nominal P j
    ‖z ^ p.b * (1 - z) ^ p.q‖ = Real.exp (columnWeightRate P z * j) := by
  dsimp
  rw [norm_mul, norm_zpow_exp h0, norm_zpow_exp (sub_ne_zero.mpr (Ne.symm h1)), ← Real.exp_add]
  congr 1
  simp only [columnWeightRate, Beta.nominal, Parameters.b, Parameters.q]
  push_cast
  ring

/-- The normalized row phase is the physical row weight plus the difference of outer phases. -/
theorem row_phase_weight {P : Parameters} (hP : Admissible P) (C : Curve P) (z : ℂ) :
    (P.n0 : ℝ) * upperRowPhase C z =
      (P.n0 : ℝ) * ((C.g 0 z).re - (C.g 2 z).re) + rowWeightRate P z := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP.1
  unfold upperRowPhase rowWeightRate
  simp only [Complex.sub_re]
  push_cast
  field_simp [hn]
  ring

theorem column_phase_weight {P : Parameters} (hP : Admissible P) (C : Curve P) (z : ℂ) :
    (P.n0 : ℝ) * upperColumnPhase C z =
      (P.n0 : ℝ) * ((C.g 2 z).re - (C.g 3 z).re) + columnWeightRate P z := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP.1
  unfold upperColumnPhase columnWeightRate
  simp only [Complex.sub_re]
  field_simp [hn]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
