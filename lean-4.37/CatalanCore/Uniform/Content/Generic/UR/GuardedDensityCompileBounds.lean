module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompile

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR
namespace GuardedDensity

/-- Every actual floor at this site is covered by the bounded compiler. -/
noncomputable def IExpr.FloorBound (B : ℕ) (env : List ℤ) (x : ℝ) : IExpr → Prop
  | .coefficient _ => True
  | .floor a => -(B : ℤ) ≤ ⌊a.cont env x⌋ ∧ ⌊a.cont env x⌋ ≤ B
  | .add a b => a.FloorBound B env x ∧ b.FloorBound B env x
  | .neg a => a.FloorBound B env x
  | .mul a b => a.FloorBound B env x ∧ b.FloorBound B env x
  | .mod a _ => a.FloorBound B env x

noncomputable def Guard.FloorBound (B : ℕ) (env : List ℤ) (x : ℝ) : Guard → Prop
  | .affine _ _ => True
  | .integer a b _ => a.FloorBound B env x ∧ b.FloorBound B env x
  | .and a b => a.FloorBound B env x ∧ b.FloorBound B env x
  | .or a b => a.FloorBound B env x ∧ b.FloorBound B env x
  | .not a => a.FloorBound B env x

end GuardedDensity

open GuardedDensity

/-- The bound follows the continuum's actual branch and actual inclusive sum indices.
It also covers floors in guards, range endpoints, and residue widths. -/
noncomputable def GExpr.FloorBound (B : ℕ) (env : List ℤ) (x : ℝ) : GExpr → Prop
  | .affine _ _ _ => True
  | .integer a => a.FloorBound B env x
  | .add a b => a.FloorBound B env x ∧ b.FloorBound B env x
  | .scale _ a => a.FloorBound B env x
  | .indexScale _ a => a.FloorBound B env x
  | .choose g a b => by
      classical
      exact g.FloorBound B env x ∧
        (if g.cont env x then a.FloorBound B env x else b.FloorBound B env x)
  | .min a b => a.FloorBound B env x ∧ b.FloorBound B env x
  | .max a b => a.FloorBound B env x ∧ b.FloorBound B env x
  | .sum lo hi body => lo.FloorBound B env x ∧ hi.FloorBound B env x ∧
      ∀ i ∈ GExpr.indices (lo.cont env x) (hi.cont env x), body.FloorBound B (i :: env) x
  | .labels order body => ∀ i ∈ order, body.FloorBound B (i :: env) x
  | .residue a => (IExpr.floor a.toAffine).FloorBound B env x

/-- The approved compact finite-index datum, including all hidden floor sites. -/
def GExpr.CompactFloorBounds (E : GExpr) (X : ℚ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ B : ℕ, ∀ x : ℝ, b ≤ x → x ≤ (X : ℝ) →
    E.FloorBound B [] x

end CatalanCore.Uniform.Content.Generic.UR
