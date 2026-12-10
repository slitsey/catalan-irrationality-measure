module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamDefs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Matrix
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Matrix
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem diagonal_sandwich (d e : Fin 4 → ℂ) (he : ∀ a, e a ≠ 0) (A : Mat) (r a : Fin 4) :
    (diagonal d * A * (diagonal e)⁻¹) r a = d r * A r a * (e a)⁻¹ := by
  rw [StepsProof.diagonal_inv e he,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem sandwich_single (d e : Fin 4 → ℂ) (he : ∀ a, e a ≠ 0) (r a : Fin 4) (c : ℂ) :
    diagonal d * single r a c * (diagonal e)⁻¹ = single r a (d r*c*(e a)⁻¹) := by
  ext i j
  rw [diagonal_sandwich d e he]
  by_cases hi : r = i <;> by_cases hj : a = j
  · subst i; subst j; simp
  · simp [Matrix.single_apply,hi,hj]
  · simp [Matrix.single_apply,hi,hj]
  · simp [Matrix.single_apply,hi,hj]

theorem outerSide_entry_ne_zero {P : Parameters} (C : Curve P) (j : ℕ) (upper : Bool) (x : ℝ) (a : Fin 4) :
    outerSide C j upper x a a ≠ 0 := by
  fin_cases a <;> simp [outerSide,freePhase,Complex.exp_ne_zero]

theorem jump_entry {P : Parameters} (C : Curve P) (D : Lenses) (j : ℕ) (t k : ℂ)
    (o : Offset P) (I : Fin 9) (x : ℝ) (r a : Fin 4) :
    jump C D j t k o I x r a = outerSide C j false x r r *
      ((lensSide P D j t k o I false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x *
        lensSide P D j t k o I true x) r a * (outerSide C j true x a a)⁻¹ := by
  let d : Fin 4 → ℂ := fun a => outerSide C j false x a a
  let e : Fin 4 → ℂ := fun a => outerSide C j true x a a
  have hd : diagonal d = outerSide C j false x := by simp only [d,outerSide,Matrix.diagonal_apply_eq]
  have he : diagonal e = outerSide C j true x := by simp only [e,outerSide,Matrix.diagonal_apply_eq]
  have hh := diagonal_sandwich d e (outerSide_entry_ne_zero C j true x) ((lensSide P D j t k o I false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x * lensSide P D j t k o I true x) r a
  rw [hd,he] at hh
  simpa only [d,e,jump,Matrix.mul_assoc] using hh

theorem norm_single_le (r a : Fin 4) (c : ℂ) : ‖(single r a c : Mat)‖ ≤ 4*‖c‖ := by
  apply LimitProof.matrix_norm_le (norm_nonneg c)
  intro i j
  by_cases hi : r = i <;> by_cases hj : a = j <;> simp [Matrix.single_apply,hi,hj]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams


