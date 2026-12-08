module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Defs

@[expose] public section

set_option linter.style.longLine false

/-! # The evaluator: its settings, and what one step must achieve -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory

/-- A Gaussian rational. -/
noncomputable def toC (w : ℚ × ℚ) : ℂ := ⟨w.1, w.2⟩

/-- The settings of the evaluator: cut the ends at `2^(-D L)` (`D` the denominator of `s`), use `H` pieces on each side, keep within
`ρ` of the curve and within `ε` of the integrand. `M` is for the search for the start, `m` and `B` (degree, precision) for the guess. -/
structure Params where
  L : ℕ
  H : ℕ
  ρ : ℚ
  ε : ℚ
  M : ℕ
  m : ℕ
  B : ℕ

/-- The result of a step from `a` to `b`: the value `v` of the curve at `b`, and the integral `I` over the step, both approximate. -/
structure Step where
  v : ℚ × ℚ
  I : ℚ × ℚ

/-- A step from `a`, where the curve is within `ρ` of `w`, is sound if it makes a correct piece. -/
def Step.Sound {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) (a b : ℚ) (w : ℚ × ℚ) (s : Step) : Prop :=
  ∃ (Φ G : ℝ → ℂ) (r ε : ℝ), A.PieceOK lo hi a b Φ G r p.ρ ε ∧ Φ b = toC s.v ∧ ‖toC w - Φ a‖ + p.ρ ≤ r ∧
    ‖(∫ t in (a : ℝ)..b, G t) - toC s.I‖ + |(b : ℝ) - a| * ε ≤ |(b : ℝ) - a| * p.ε

end CatalanCore.Uniform.Decay.Machine
