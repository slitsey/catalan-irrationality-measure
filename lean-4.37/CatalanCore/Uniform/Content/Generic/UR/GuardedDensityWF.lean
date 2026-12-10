module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityBounds
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompileBounds

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR
namespace GuardedDensity

/-- At an identically integral floor, a positive endpoint displacement preserves the floor.
Negative displacements do not; derived ceilings use this rule on the negated argument. -/
def Affine.FloorTie (a : Affine) (env : List ℤ) : Prop :=
  a.slope.eval env = 0 →
    (∃ k : ℤ, a.intercept.eval env = (k : ℚ)) → 0 ≤ a.offset.eval env

/-- Only an identically zero affine comparison needs an explicit tie condition. -/
def Affine.GuardTie (a : Affine) (env : List ℤ) (strict : Bool) : Prop :=
  a.slope.eval env = 0 → a.intercept.eval env = 0 →
    if strict then a.offset.eval env ≤ 0 else 0 ≤ a.offset.eval env

def IExpr.ZeroTies (env : List ℤ) : IExpr → Prop
  | .coefficient _ => True
  | .floor a => a.FloorTie env
  | .add a b => a.ZeroTies env ∧ b.ZeroTies env
  | .neg a => a.ZeroTies env
  | .mul a b => a.ZeroTies env ∧ b.ZeroTies env
  | .mod a _ => a.ZeroTies env

def Guard.ZeroTies (env : List ℤ) : Guard → Prop
  | .affine a strict => a.GuardTie env strict
  | .integer a b _ => a.ZeroTies env ∧ b.ZeroTies env
  | .and a b => a.ZeroTies env ∧ b.ZeroTies env
  | .or a b => a.ZeroTies env ∧ b.ZeroTies env
  | .not a => a.ZeroTies env

end GuardedDensity

open GuardedDensity

/-- The stable-zero-site condition is structural; it never assumes an error conclusion.
Both choice payloads are checked, because a tied comparison may select either one. -/
noncomputable def GExpr.ZeroTies (X : ℚ) (env : List ℤ) : GExpr → Prop
  | .affine _ _ _ => True
  | .integer a => a.ZeroTies env
  | .add a b => a.ZeroTies X env ∧ b.ZeroTies X env
  | .scale _ a => a.ZeroTies X env
  | .indexScale _ a => a.ZeroTies X env
  | .choose g a b =>
      (g.ZeroTies env ∨
        ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → a.contAt env x = b.contAt env x) ∧
      a.ZeroTies X env ∧ b.ZeroTies X env
  | .min a b => a.ZeroTies X env ∧ b.ZeroTies X env
  | .max a b => a.ZeroTies X env ∧ b.ZeroTies X env
  | .sum lo hi body => lo.ZeroTies env ∧ hi.ZeroTies env ∧
      ∀ i : ℤ, (∃ x : ℝ, 0 < x ∧ x ≤ (X : ℝ) ∧
        i ∈ GExpr.indices (lo.cont env x) (hi.cont env x)) → body.ZeroTies X (i :: env)
  | .labels order body => ∀ i ∈ order, body.ZeroTies X (i :: env)
  | .residue a => a.toAffine.FloorTie env

/-- Approved generic-B data. Endpoint-error constants are the frozen rational offsets
in the syntax, so no semantic comparison or compiler conclusion is a field. -/
structure GExpr.WFCore (E : GExpr) (X : ℚ) where
  window_pos : 0 < X
  compact : E.CompactFloorBounds X
  ties : E.ZeroTies X []
  envelope : E.Envelope X

/-- Finite compilation additionally needs the exact generic-A tail datum.
Uniform/sparse comparison uses only WFCore and imposes no eventual periodicity. -/
structure GExpr.WF (E : GExpr) (X : ℚ) extends GExpr.WFCore E X where
  tail : E.Tail X

/-- The compact datum supplies the finite floor enumeration used by the head compiler. -/
noncomputable def GExpr.WF.headBound {E : GExpr} {X : ℚ} (h : E.WF X) : ℕ :=
  Classical.choose (h.compact (h.tail.start : ℝ)⁻¹
    (inv_pos.mpr (Rat.cast_pos.mpr h.tail.start_pos)))

theorem GExpr.WF.headBound_spec {E : GExpr} {X : ℚ} (h : E.WF X) :
    ∀ x : ℝ, (h.tail.start : ℝ)⁻¹ ≤ x → x ≤ (X : ℝ) →
      E.FloorBound h.headBound [] x :=
  Classical.choose_spec (h.compact (h.tail.start : ℝ)⁻¹
    (inv_pos.mpr (Rat.cast_pos.mpr h.tail.start_pos)))

end CatalanCore.Uniform.Content.Generic.UR
