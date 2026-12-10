module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ReflectionMatrices
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Diagonal
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def reflectionSign : Mat := diagonal (![1,1,1,-1] : Fin 4 → ℂ)
noncomputable def reflectionGauge {P : Parameters} (C : Curve P) (j : ℕ) : Mat :=
  diagonal (![1,freePhase C j^2,1,-1] : Fin 4 → ℂ)

theorem reflectionSign_mul : reflectionSign*reflectionSign = 1 := by
  rw [reflectionSign,Matrix.diagonal_mul_diagonal]
  ext r a
  by_cases h : r = a
  · subst r; fin_cases a <;> norm_num
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply,h]

theorem reflectionGauge_unit {P : Parameters} (C : Curve P) (j : ℕ) : IsUnit (reflectionGauge C j) := by
  rw [reflectionGauge,Matrix.isUnit_diagonal,Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [freePhase,Complex.exp_ne_zero]

theorem reflectionGauge_norm_le {P : Parameters} (C : Curve P) (j : ℕ) : ‖reflectionGauge C j‖ ≤ 4 := by
  suffices h : ‖reflectionGauge C j‖ ≤ 4*1 by simpa using h
  apply LimitProof.matrix_norm_le (by norm_num)
  intro r a
  by_cases h : r = a
  · subst r; fin_cases a <;> simp [reflectionGauge,freePhase_norm,norm_pow]
  · simp [reflectionGauge,Matrix.diagonal_apply_ne _ h]

theorem reflectionGauge_inv_norm_le {P : Parameters} (C : Curve P) (j : ℕ) : ‖(reflectionGauge C j)⁻¹‖ ≤ 4 := by
  have hd : ∀ a : Fin 4, (![1,freePhase C j^2,1,-1] : Fin 4 → ℂ) a ≠ 0 := by
    intro a; fin_cases a <;> simp [freePhase,Complex.exp_ne_zero]
  rw [reflectionGauge,StepsProof.diagonal_inv _ hd]
  suffices h : ‖diagonal (fun a => ((![1,freePhase C j^2,1,-1] : Fin 4 → ℂ) a)⁻¹)‖ ≤ 4*1 by simpa using h
  apply LimitProof.matrix_norm_le (by norm_num)
  intro r a
  by_cases h : r = a
  · subst r; fin_cases a <;> simp [freePhase_norm,norm_pow]
  · simp [Matrix.diagonal_apply_ne _ h]

theorem reflected_error_bound {P : Parameters} (C : Curve P) (j : ℕ) (A : Mat) :
    ‖reflectionGauge C j*entryConjugate A*(reflectionGauge C j)⁻¹-1‖ ≤ 64*‖A-1‖ := by
  let T := reflectionGauge C j
  have hT := reflectionGauge_unit C j
  have hTi := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  have he : T*entryConjugate A*T⁻¹-1 = T*entryConjugate (A-1)*T⁻¹ := by
    rw [entryConjugate_sub,entryConjugate_one]
    noncomm_ring [hTi]
  rw [he]
  calc
    _ ≤ ‖T‖*‖entryConjugate (A-1)‖*‖T⁻¹‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 4*(4*‖A-1‖)*4 := by
      gcongr
      · exact reflectionGauge_norm_le C j
      · exact entryConjugate_norm_le _
      · exact reflectionGauge_inv_norm_le C j
    _ = _ := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

