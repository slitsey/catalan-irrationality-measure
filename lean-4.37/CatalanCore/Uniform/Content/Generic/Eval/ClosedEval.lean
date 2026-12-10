module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalPreciseExpression

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

namespace ClosedExpr

/-- Certified rational enclosure at width at most `2^-k` on well-formed input.
Both values of the legacy flag select the Taylor evaluator. -/
def enclose (e : ClosedExpr) (k : ℕ) (_gauss : Bool) : ℚ × ℚ :=
  e.enclosePrecise k

theorem enclose_sound (e : ClosedExpr) (h : e.WF) (k : ℕ) (gauss : Bool) :
    ((e.enclose k gauss).1 : ℝ) ≤ e.eval ∧ e.eval ≤ (e.enclose k gauss).2 :=
  enclosePrecise_sound e h k

theorem enclose_width (e : ClosedExpr) (h : e.WF) (k : ℕ) (gauss : Bool) :
    ((e.enclose k gauss).2 : ℝ) - (e.enclose k gauss).1 ≤ 1 / (2 : ℝ) ^ k :=
  enclosePrecise_width e h k

end ClosedExpr

end CatalanCore.Uniform.Content.Generic.UR
