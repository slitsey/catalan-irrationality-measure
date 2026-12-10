module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.NominalLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.PowerWeights
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.ReflectedWeights

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric Matrix

theorem norm_outerEntry {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) (a : Fin 4) :
    ‖outerEntry C j z a‖ = Real.exp ((P.n0 * j : ℝ) * (C.g a (upperProjection z)).re) := by
  have hh := StepsProof.norm_outer_entry C j z a
  simpa only [outer, Matrix.diagonal_apply_eq, outerEntry, phase_real_reflection] using hh

theorem norm_inverse_outerEntry {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) (a : Fin 4) :
    ‖(outerEntry C j z a)⁻¹‖ = Real.exp (-((P.n0 * j : ℝ) * (C.g a (upperProjection z)).re)) := by
  rw [norm_inv, norm_outerEntry, Real.exp_neg]

theorem outer_inverse_eq_diagonal {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) :
    (outer C j z)⁻¹ = diagonal (fun a => (outerEntry C j z a)⁻¹) := by
  rw [outer_eq_diagonal, StepsProof.diagonal_inv _ (outerEntry_ne_zero C j z)]

theorem root_outer_weight_reflected {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (z : ℂ) (a : Fin 2) :
    ‖outerEntry C j z (Fin.castLE (by decide : 2 ≤ 4) a)‖ *
      ‖Beta.z₂ z ^ ((if a = 0 then -1 else 1) * (Beta.nominal P j).g)‖ ≤
        Real.exp (columnRate C z * j) := by
  have hh := root_outer_weight_bound hP C j (upperProjection_mem z) a
  have he : ‖Beta.z₂ (upperProjection z) ^ ((if a = 0 then -1 else 1) * (Beta.nominal P j).g)‖ =
      ‖Beta.z₂ z ^ ((if a = 0 then -1 else 1) * (Beta.nominal P j).g)‖ := by
    simp only [norm_zpow, reflected_root_norm]
  rw [he] at hh
  rw [norm_outerEntry]
  simpa only [columnRate, upperProjection_eq_self (upperProjection_mem z), mul_comm] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
