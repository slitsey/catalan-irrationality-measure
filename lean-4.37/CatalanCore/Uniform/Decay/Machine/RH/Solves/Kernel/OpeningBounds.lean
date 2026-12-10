module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.CoefficientNorm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.BandNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Openings

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric

theorem row_coefficient_weight_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {t z : ℂ} (ht : ‖t‖ = 1) (h0 : z ≠ 0) (h1 : z ≠ 1) (right : Bool)
    (hphase : 0 ≤ upperRowPhase C z) :
    ‖(rawRowWeight (Beta.nominal P j) t right z)⁻¹‖ *
      Real.exp ((P.n0 * j : ℝ) * (C.g 2 z).re) ≤
      (((if right then 2 else 1) / Real.pi) * ‖Beta.sq z‖) *
        Real.exp ((P.n0 * j : ℝ) * (C.g 0 z).re) := by
  have hr : -rowWeightRate P z + (P.n0 : ℝ) * (C.g 2 z).re ≤ (P.n0 : ℝ) * (C.g 0 z).re := by
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) P.n0) hphase
    rw [row_phase_weight hP C z] at hh
    linarith
  rw [nominal_inverse_rawRowWeight_norm P j ht h0 h1]
  have hc : 0 ≤ ((if right then 2 else 1) / Real.pi) * ‖Beta.sq z‖ := by
    cases right <;> positivity
  calc
    _ = (((if right then 2 else 1) / Real.pi) * ‖Beta.sq z‖) *
        Real.exp ((-rowWeightRate P z + (P.n0 : ℝ) * (C.g 2 z).re) * j) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (((if right then 2 else 1) / Real.pi) * ‖Beta.sq z‖) *
        Real.exp (((P.n0 : ℝ) * (C.g 0 z).re) * j) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg j))) hc
    _ = _ := by congr 2; ring

theorem column_coefficient_weight_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hphase : 0 ≤ upperColumnPhase C z) :
    let p := Beta.nominal P j
    ‖(z ^ p.b * (1 - z) ^ p.q)⁻¹‖ * Real.exp (-((P.n0 * j : ℝ) * (C.g 2 z).re)) ≤
      Real.exp (-((P.n0 * j : ℝ) * (C.g 3 z).re)) := by
  dsimp
  have hr : -columnWeightRate P z - (P.n0 : ℝ) * (C.g 2 z).re ≤ -(P.n0 : ℝ) * (C.g 3 z).re := by
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) P.n0) hphase
    rw [column_phase_weight hP C z] at hh
    linarith
  rw [nominal_inverse_columnWeight_norm P j h0 h1, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) j)]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

