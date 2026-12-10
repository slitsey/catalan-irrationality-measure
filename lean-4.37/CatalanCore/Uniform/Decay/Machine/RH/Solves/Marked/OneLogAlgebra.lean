module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Algebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix
open scoped Matrix.Norms.Operator

noncomputable def oneLogDen : ℂ := 2 * Real.pi * Complex.I

noncomputable def oneLogFrame (A B C D f L R s q : ℂ) : Mat :=
  triangular (-A * R / oneLogDen + B * q / 2) (-C * R / oneLogDen + D * q / 2)
    (f * L / oneLogDen)
    (-f * A * L ^ 2 / (2 * oneLogDen ^ 2) + f * B * s / 4)
    (-f * C * L ^ 2 / (2 * oneLogDen ^ 2) + f * D * s / 4)

theorem oneLogDen_ne_zero : oneLogDen ≠ 0 := by
  simp [oneLogDen, Real.pi_ne_zero, Complex.I_ne_zero]

/-- The quadratic logarithm restores the iterated row-column entry at the common endpoint. -/
theorem oneLogFrame_left (A B C D f l w : ℂ) :
    oneLogFrame A B C D f (l - Real.pi * Complex.I) l (-w) w * triangular 0 0 f 0 0 =
      oneLogFrame A B C D f (l + Real.pi * Complex.I) l w w := by
  unfold oneLogFrame
  rw [triangular_mul]
  congr 1 <;> field_simp [oneLogDen_ne_zero] <;> dsimp [oneLogDen] <;> ring

theorem oneLogFrame_right (A B C D f l w : ℂ) :
    oneLogFrame A B C D f l (l + Real.pi * Complex.I) w (-w) *
        triangular (A + w * B) (C + w * D) 0 0 0 =
      oneLogFrame A B C D f l (l - Real.pi * Complex.I) w w := by
  unfold oneLogFrame
  rw [triangular_mul]
  congr 1 <;> field_simp [oneLogDen_ne_zero] <;> dsimp [oneLogDen] <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
