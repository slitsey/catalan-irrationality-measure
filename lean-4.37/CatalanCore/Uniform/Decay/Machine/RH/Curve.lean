module

public import CatalanCore.Uniform.Decay.Machine.RH.Ends
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # The curve of a design -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-! ## 7. The curve of a design -/

/-- The two sheets `y`, `y'` meet at a simple end `e`, as `(τ - e) ^ s` with `s = 1/2` or `-1/2`. Only the closed upper half plane is used. -/
def MeetAt (s : ℂ) (e : ℝ) (y y' : ℂ → ℂ) : Prop := ∃ a b : ℂ → ℂ, AnalyticAt ℂ a e ∧ AnalyticAt ℂ b e ∧ b e ≠ 0 ∧
  ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im → y z = a z + b z * (z - e) ^ s ∧ y' z = a z - b z * (z - e) ^ s

/-- `y` has at `e` a pole `c / (τ - e)`, or none if `c = 0`. -/
def PoleAt (c : ℝ) (e : ℝ) (y : ℂ → ℂ) : Prop := ∃ a : ℂ → ℂ, AnalyticAt ℂ a e ∧ ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im → y z = c / (z - e) + a z

/-- **The curve of a Beta design**: four sheets `y` on the closed upper half plane, and their integrals `g`, with the shape of G239's curve. -/
structure Curve (P : Parameters) extends Ends where
  y : Fin 4 → ℂ → ℂ
  g : Fin 4 → ℂ → ℂ
  /-- The values at infinity of `g₀ - log τ`, `g₁`, `g₂` and `g₃ + log τ`. -/
  l : Fin 4 → ℝ
  y_holo : ∀ k, DifferentiableOn ℂ (y k) {z | 0 < z.im}
  /-- Across each interval a sheet continues the conjugate of itself or of its partner. -/
  y_real : ∀ I, ∀ x ∈ toEnds.interval I, x ≠ 0 → ∀ k, (∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → y k z = F z) ∧
    (starRingEnd ℂ) (y k x) = y (Ends.sheet I k) x
  -- the signs
  row_band : ∀ x ∈ toEnds.interval 1 ∪ toEnds.interval 7, 0 < (y 2 x).im
  col_band : ∀ x ∈ toEnds.interval 4, 0 < (y 3 x).im
  saturated : ∀ x ∈ toEnds.interval 2, (y 1 x).re < (y 0 x).re
  gap_left : ∀ x ∈ toEnds.interval 0, (y 2 x).re < (y 0 x).re
  gap_one : ∀ x ∈ toEnds.interval 6, (y 2 x).re < (y 0 x).re
  gap_right : ∀ x ∈ toEnds.interval 8, (y 0 x).re < (y 2 x).re
  col_left : ∀ x ∈ Ioo 0 s₁, (y 3 x).re < (y 2 x).re
  col_right : ∀ x ∈ toEnds.interval 5, (y 2 x).re < (y 3 x).re
  -- the ends
  end_uL : MeetAt (1 / 2) uL (y 0) (y 2) ∧ PoleAt 0 uL (y 1) ∧ PoleAt 0 uL (y 3)
  end_cb : MeetAt (1 / 2) cb (y 0) (y 1) ∧ PoleAt 0 cb (y 2) ∧ PoleAt 0 cb (y 3)
  end_s₁ : MeetAt (1 / 2) s₁ (y 2) (y 3) ∧ PoleAt 0 s₁ (y 0) ∧ PoleAt 0 s₁ (y 1)
  end_s₂ : MeetAt (1 / 2) s₂ (y 2) (y 3) ∧ PoleAt 0 s₂ (y 0) ∧ PoleAt 0 s₂ (y 1)
  end_m₁ : MeetAt (1 / 2) m₁ (y 0) (y 2) ∧ PoleAt 0 m₁ (y 1) ∧ PoleAt 0 m₁ (y 3)
  end_m₂ : MeetAt (1 / 2) m₂ (y 0) (y 2) ∧ PoleAt 0 m₂ (y 1) ∧ PoleAt 0 m₂ (y 3)
  end_neg_one : MeetAt (-1 / 2) (-1) (y 0) (y 2) ∧ PoleAt 0 (-1) (y 1) ∧ PoleAt 0 (-1) (y 3)
  end_zero : PoleAt (-(P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0) 0 (y 0) ∧ PoleAt (-(P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0) 0 (y 1) ∧
    PoleAt 0 0 (y 2) ∧ PoleAt (-P.b0 / P.n0) 0 (y 3)
  end_one : PoleAt 0 1 (y 2) ∧ PoleAt (-P.q0 / P.n0) 1 (y 3) ∧ ∃ a b : ℂ → ℂ, AnalyticAt ℂ a 1 ∧ AnalyticAt ℂ b 1 ∧ ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 ≤ z.im →
    y 0 z = (P.h0 / P.n0 : ℝ) / (z - 1) + a z + b z * (z - 1) ^ (-1 / 2 : ℂ) ∧ y 1 z = (P.h0 / P.n0 : ℝ) / (z - 1) + a z - b z * (z - 1) ^ (-1 / 2 : ℂ)
  -- the integrals
  g_cont : ∀ k, ContinuousOn (g k) {z | 0 ≤ z.im}
  g_deriv : ∀ k, ∀ z : ℂ, 0 < z.im → HasDerivAt (g k) (y k z + (![
      (P.g0 / P.n0 : ℝ) / Beta.sq z - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
      -((P.g0 / P.n0 : ℝ) / Beta.sq z) - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
      0, (P.b0 / P.n0 : ℝ) / z + (P.q0 / P.n0 : ℝ) / (z - 1)] : Fin 4 → ℂ) k) z
  g_infty : ∀ k, Tendsto (fun z => g k z - (![1, 0, 0, -1] : Fin 4 → ℂ) k * Complex.log z) (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 (l k : ℂ))
  g_sum : ∀ z : ℂ, 0 ≤ z.im → ∑ k, g k z = 0
  g_cb : (g 0 cb - g 1 cb).re = 0
  /-- The two row bands have the same constant: the period equation. -/
  g_row : ∀ x : ℝ, x = uL ∨ x = m₂ → (g 0 x - g 2 x).re - P.g0 / P.n0 * Real.log ‖Beta.z₂ x‖ + P.h0 / P.n0 * Real.log |1 - 1 / x| -
    (P.n0 + P.b0 + P.q0 + P.g0) / P.n0 * Real.log |x| = 0
  g_col : (g 2 s₁ - g 3 s₁).re + P.b0 / P.n0 * Real.log s₁ + P.q0 / P.n0 * Real.log (1 - s₁) = 0

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The exponent of a step. -/
noncomputable def exponent : Beta.Move → ℝ
  | .n => C.l 3 - C.l 0 + Real.log 2
  | .ng => C.l 3 - C.l 1
  | .b => (C.g 3 0).re - C.l 3
  | .q => C.l 3 - (C.g 3 1).re
  | .T => (C.g 2 0).re - C.l 2
  | .T₁ => C.l 2 - (C.g 2 1).re

/-- **The rate of decay.** -/
noncomputable def rate : ℝ := -(P.n0 * ((Beta.word P).map C.exponent).sum) / 2

/-- The height of the disc at a point of the loop. -/
noncomputable def height (z : ℂ) : ℝ :=
  P.n0 * (-(C.g 3 z).re + max ((C.g 0 z).re - P.g0 / P.n0 * Real.log ‖Beta.z₂ z‖) ((C.g 1 z).re + P.g0 / P.n0 * Real.log ‖Beta.z₂ z‖)) +
    (P.h0 + P.q0) * Real.log ‖1 - z‖ - (P.n0 + P.q0 + P.g0 + P.h0) * Real.log ‖z‖

/-- The disc `exp (-ρ j)` is reached: some loop round `0` stays below the height `ρ`. Its upper half is given; the lower half is its reflection. -/
def Reaches (ρ : ℝ) : Prop := ∃ γ : ℝ → ℂ, Continuous γ ∧ ((γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1) ∧
  ((γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im) ∧ ∀ s ∈ Icc (0 : ℝ) 1, C.height (γ s) < ρ

/-- The size of the row jump, on the real line outside `[-1, 1]`. -/
noncomputable def rowPhase (x : ℝ) : ℝ :=
  (C.g 0 x - C.g 2 x).re - P.g0 / P.n0 * Real.log ‖Beta.z₂ x‖ + P.h0 / P.n0 * Real.log |1 - 1 / x| - (P.n0 + P.b0 + P.q0 + P.g0) / P.n0 * Real.log |x|

/-- The size of the column jump, on `(0, 1)`. -/
noncomputable def colPhase (x : ℝ) : ℝ := (C.g 2 x - C.g 3 x).re + P.b0 / P.n0 * Real.log x + P.q0 / P.n0 * Real.log (1 - x)

/-- The size of the first lens. -/
noncomputable def lensPhase (z : ℂ) : ℝ := (C.g 1 z - C.g 0 z).re + 2 * (P.g0 / P.n0) * Real.log ‖Beta.z₂ z‖

end Curve

end CatalanCore.Uniform.Decay.Machine.RH
