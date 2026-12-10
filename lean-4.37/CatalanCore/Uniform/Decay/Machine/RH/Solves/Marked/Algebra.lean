module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.GlobalJumpLocal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix Filter Topology MeasureTheory Set
open scoped Matrix.Norms.Operator

/-- The row and column triangular factors, with their two iterated entries retained. -/
noncomputable def triangular (a b c d e : ℂ) : Mat :=
  !![1, 0, a, d; 0, 1, b, e; 0, 0, 1, c; 0, 0, 0, 1]

theorem triangular_mul (a b c d e a' b' c' d' e' : ℂ) :
    triangular a b c d e * triangular a' b' c' d' e' =
      triangular (a + a') (b + b') (c + c') (d + d' + a * c') (e + e' + b * c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangular, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem triangular_zero : triangular 0 0 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangular, Matrix.one_apply]

theorem triangular_mul_inverse (a b c d e : ℂ) :
    triangular a b c d e * triangular (-a) (-b) (-c) (a * c - d) (b * c - e) = 1 := by
  rw [triangular_mul]
  convert triangular_zero using 1 <;> congr 1 <;> ring

theorem triangular_inverse_mul (a b c d e : ℂ) :
    triangular (-a) (-b) (-c) (a * c - d) (b * c - e) * triangular a b c d e = 1 := by
  rw [triangular_mul]
  convert triangular_zero using 1 <;> congr 1 <;> ring

theorem triangular_unit (a b c d e : ℂ) : IsUnit (triangular a b c d e) :=
  isUnit_iff_exists.mpr ⟨_, triangular_mul_inverse a b c d e, triangular_inverse_mul a b c d e⟩

theorem triangular_inverse (a b c d e : ℂ) :
    (triangular a b c d e)⁻¹ = triangular (-a) (-b) (-c) (a * c - d) (b * c - e) :=
  Matrix.inv_eq_right_inv (triangular_mul_inverse a b c d e)

theorem triangular_analytic {a b c d e : ℂ → ℂ} {x : ℂ}
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) (hc : AnalyticAt ℂ c x)
    (hd : AnalyticAt ℂ d x) (he : AnalyticAt ℂ e x) :
    AnalyticAt ℂ (fun z => triangular (a z) (b z) (c z) (d z) (e z)) x := by
  apply analyticAt_matrix_of_entries
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [triangular, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first | exact ha | exact hb | exact hc | exact hd | exact he | exact analyticAt_const

/-- The two cross terms are necessary when row and column jumps meet. -/
theorem triangular_jump (a b c d e A B C D E u v w s t : ℂ)
    (ha : A = a + u) (hb : B = b + v) (hc : C = c + w)
    (hd : D = d + s + a * w) (he : E = e + t + b * w) :
    triangular A B C D E = triangular a b c d e * triangular u v w s t := by
  rw [triangular_mul, ha, hb, hc, hd, he]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
