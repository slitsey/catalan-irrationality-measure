module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Shear

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Matrix Filter Topology Set
open scoped Matrix.Norms.Operator

noncomputable def rawFrame (d : Fin 4 → ℂ) (s t : ℂ) : Mat :=
  diagonal d + single 0 2 s + single 1 2 t

theorem rawFrame_factor (d : Fin 4 → ℂ) (s t : ℂ) (hd : d 2 ≠ 0) :
    rawFrame d s t = shear (s / d 2) (t / d 2) * diagonal d := by
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [rawFrame, shear, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply,
      Matrix.diagonal_apply, Matrix.one_apply, hd]

theorem rawFrame_unit (d : Fin 4 → ℂ) (s t : ℂ) (hd : ∀ a, d a ≠ 0) :
    IsUnit (rawFrame d s t) := by
  rw [rawFrame_factor d s t (hd 2)]
  apply IsUnit.mul
  · rw [shear_eq_triangular]
    exact triangular_unit _ _ _ _ _
  · rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro a
    exact isUnit_iff_ne_zero.mpr (hd a)

theorem rawFrame_mul_shear (d : Fin 4 → ℂ) (s t u v : ℂ) :
    rawFrame d s t * shear u v = rawFrame d (s + d 0 * u) (t + d 1 * v) := by
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [rawFrame, shear, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    <;> ring

theorem rawFrame_analytic {d : Fin 4 → ℂ → ℂ} {s t : ℂ → ℂ} {z : ℂ}
    (hd : ∀ a, AnalyticAt ℂ (d a) z) (hs : AnalyticAt ℂ s z) (ht : AnalyticAt ℂ t z) :
    AnalyticAt ℂ (fun w => rawFrame (fun a => d a w) (s w) (t w)) z := by
  apply analyticAt_matrix_of_entries
  intro i a
  fin_cases i <;> fin_cases a <;>
    simp [rawFrame, Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply]
    <;> first | exact hd _ | exact hs | exact ht | exact analyticAt_const

#print axioms rawFrame_unit
#print axioms rawFrame_mul_shear
#print axioms rawFrame_analytic

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
