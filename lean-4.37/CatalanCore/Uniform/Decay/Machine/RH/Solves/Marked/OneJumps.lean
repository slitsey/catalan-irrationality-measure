module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneAlgebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix
open scoped Matrix.Norms.Operator

noncomputable def oneRowFactor (p : Beta.Tuple) (z : ℂ) : ℂ :=
  2 * Real.pi * Complex.I * ((1 - 1 / z) ^ p.h * z ^ (-p.C) / Beta.sq z)

noncomputable def oneRowDensityA (p : Beta.Tuple) (t k z : ℂ) : ℂ :=
  oneRowFactor p z * ((-t / 4) * Beta.z₂ z ^ (-p.g) + (-(t * k) / 4) * Beta.z₁ z ^ (-p.g))

noncomputable def oneRowDensityB (p : Beta.Tuple) (t k z : ℂ) : ℂ :=
  Beta.sq z * oneRowFactor p z * ((-t / 4) * Beta.z₂ z ^ (-p.g) - (-(t * k) / 4) * Beta.z₁ z ^ (-p.g))

theorem one_raw_right_jump (p : Beta.Tuple) (t k : ℂ) {x : ℝ} (hx : 1 < x) (z : ℂ) :
    oneBase (Beta.sq z) * Beta.jump p t k x z =
      triangular (oneRowDensityA p t k z) (oneRowDensityB p t k z) 0 0 0 * oneBase (Beta.sq z) := by
  have hn : ¬x < -1 := by linarith
  have h0 : ¬x < 0 := by linarith
  have h1 : ¬x < 1 := not_lt.mpr hx.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Beta.jump, hn, h0, h1, oneBase, triangular, oneRowDensityA, oneRowDensityB,
      oneRowFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem one_raw_left_jump (p : Beta.Tuple) (t k : ℂ) {x : ℝ} (hx : 0 < x ∧ x < 1) (z w : ℂ) :
    oneBase (-w) * Beta.jump p t k x z =
      triangular 0 0 (z ^ p.b * (1 - z) ^ p.q) 0 0 * oneBase w := by
  have hn : ¬x < -1 := by linarith [hx.1]
  have h0 : ¬x < 0 := not_lt.mpr hx.1.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Beta.jump, hn, h0, hx.2, oneBase, triangular, Matrix.mul_apply, Fin.sum_univ_succ]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
