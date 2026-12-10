module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Density
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Matrix

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric Matrix

/-- The inverse outer diagonal has the negative real phase. -/
theorem norm_inverse_outer_entry {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) (a : Fin 4) :
    ‖(outer C j z)⁻¹ a a‖ = Real.exp (-((P.n0 * j : ℝ) * (phase C a z).re)) := by
  unfold outer
  rw [StepsProof.diagonal_inv _ (by
    intro b
    fin_cases b <;> simp [freePhase, Complex.exp_ne_zero]), Matrix.diagonal_apply_eq, norm_inv]
  have hh := congrArg (fun x : ℝ => x⁻¹) (StepsProof.norm_outer_entry C j z a)
  simpa only [outer, Matrix.diagonal_apply_eq, Real.exp_neg] using hh

theorem nominal_root_power_norm (P : Parameters) (j : ℕ) (z : ℂ) (a : ℤ) :
    ‖Beta.z₂ z ^ (a * (Beta.nominal P j).g)‖ =
      Real.exp ((a : ℝ) * P.g0 * Real.log ‖Beta.z₂ z‖ * j) := by
  rw [norm_zpow_exp (Beta.z₂_ne_zero z)]
  congr 1
  simp only [Beta.nominal, Parameters.g]
  push_cast
  ring

/-- Both root-weighted outer columns are controlled by the same maximum phase. -/
theorem root_outer_weight_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {z : ℂ} (hz : 0 ≤ z.im) (a : Fin 2) :
    ‖Beta.z₂ z ^ ((if a = 0 then -1 else 1) * (Beta.nominal P j).g)‖ *
      Real.exp ((P.n0 * j : ℝ) * (C.g (Fin.castLE (by decide : 2 ≤ 4) a) z).re) ≤ Real.exp (columnRate C z * j) := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP.1
  rw [nominal_root_power_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold columnRate
  rw [upperProjection_eq_self hz]
  fin_cases a
  · norm_num only [Fin.castLE, Fin.ext_iff]
    calc
      _ = (P.n0 : ℝ) * ((C.g 0 z).re - P.g0 / P.n0 * Real.log ‖Beta.z₂ z‖) * j := by
        field_simp [hn]
        norm_num <;> (try ring) <;> aesop
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (Nat.cast_nonneg j)
  · norm_num only [Fin.castLE, Fin.ext_iff]
    calc
      _ = (P.n0 : ℝ) * ((C.g 1 z).re + P.g0 / P.n0 * Real.log ‖Beta.z₂ z‖) * j := by
        field_simp [hn]
        norm_num <;> (try ring) <;> aesop
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (Nat.cast_nonneg j)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof








