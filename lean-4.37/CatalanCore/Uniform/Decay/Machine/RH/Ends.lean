module

public import Mathlib

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # The limit problem -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-! ## 5. The limit problem has only the zero solution -/

/-- The ends of the intervals of the real line (the others are `-1` and `1`). -/
structure Ends where
  uL : ℝ
  cb : ℝ
  s₁ : ℝ
  s₂ : ℝ
  m₁ : ℝ
  m₂ : ℝ
  order : uL < -1 ∧ -1 < cb ∧ cb < 0 ∧ 0 < s₁ ∧ s₁ < s₂ ∧ s₂ < 1 ∧ 1 < m₁ ∧ m₁ < m₂

namespace Ends
variable (e : Ends)

/-- The intervals of the real line, in order. Number 1 is the left row band, 4 the column band and 7 the right row band. -/
def interval : Fin 9 → Set ℝ :=
  ![Iio e.uL, Ioo e.uL (-1), Ioo (-1) e.cb, Ioo e.cb e.s₁, Ioo e.s₁ e.s₂, Ioo e.s₂ 1, Ioo 1 e.m₁, Ioo e.m₁ e.m₂, Ioi e.m₂]

/-- Which sheets are exchanged on each interval. -/
def sheet : Fin 9 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 0 2, 1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1, 1, Equiv.swap 0 2, 1]

/-- The order allowed at each end, for each sheet. -/
noncomputable def endOrder : List (ℝ × (Fin 4 → ℝ)) :=
  [(e.uL, ![-1 / 4, 0, -1 / 4, 0]), (-1, ![0, 1 / 2, -1 / 2, 0]), (e.cb, ![-1 / 4, -1 / 4, 0, 0]), (e.s₁, ![0, 0, -1 / 4, -1 / 4]),
    (e.s₂, ![0, 0, -1 / 4, -1 / 4]), (1, ![0, 0, 0, 0]), (e.m₁, ![-1 / 4, 0, -1 / 4, 0]), (e.m₂, ![-1 / 4, 0, -1 / 4, 0])]

/-- A solution of the limit problem, vanishing at infinity: a row of four functions off the real line. Across interval `I`, sheet `k` above continues
sheet `sheet I k` below, with the weight `w I k`. `v` is the change of size. -/
structure LimitRow (v : ℤ) (w : Fin 9 → Fin 4 → ℂ → ℂ) (f : Fin 4 → ℂ → ℂ) : Prop where
  holo : ∀ k, DifferentiableOn ℂ (f k) {z | z.im ≠ 0}
  jump : ∀ I, ∀ x ∈ e.interval I, ∀ k, ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧
    ∀ᶠ z in 𝓝 (x : ℂ), (0 < z.im → f k z = F z) ∧ (z.im < 0 → f (sheet I k) z * w I k z = F z)
  ends : ∀ p ∈ e.endOrder, ∀ k, ∃ C : ℝ, ∀ᶠ z in 𝓝 (p.1 : ℂ), z.im ≠ 0 → ‖f k z‖ ≤ C * ‖z - p.1‖ ^ p.2 k
  infty : ∀ k, ∃ C : ℝ, ∀ᶠ z in cobounded ℂ, z.im ≠ 0 → ‖f k z‖ ≤ C * ‖z‖ ^ ((![v - 1, 0, -1, -v - 1] : Fin 4 → ℤ) k)

end Ends

end CatalanCore.Uniform.Decay.Machine.RH
