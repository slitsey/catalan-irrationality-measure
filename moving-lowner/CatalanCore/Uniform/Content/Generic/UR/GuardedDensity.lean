module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedTermsTail
public import CatalanCore.Uniform.Content.Generic.UR.DensityIntegrationSparse

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

namespace GuardedDensity

/-- Integer coefficients are evaluated after the surrounding bound indices are frozen. -/
inductive ICoeff where
  | constant (z : ℤ)
  | index (depth : ℕ)
  | add (a b : ICoeff)
  | mul (a b : ICoeff)
  deriving Repr

def ICoeff.eval (env : List ℤ) : ICoeff → ℤ
  | .constant z => z
  | .index depth => env[depth]?.getD 0
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env

structure Coeff where
  factor : ℚ
  index : ICoeff := .constant 1
  deriving Repr

def Coeff.eval (env : List ℤ) (c : Coeff) : ℚ := c.factor * c.index.eval env

/-- The two coordinates are available to index and comparison expressions. -/
inductive Coordinate where
  | physical
  | reciprocal
  deriving DecidableEq, Repr

structure Affine where
  coord : Coordinate
  intercept : Coeff
  slope : Coeff
  /-- The finite endpoint offset in the rescaled integer comparison. -/
  offset : Coeff := ⟨0, .constant 1⟩
  deriving Repr

noncomputable def Affine.cont (a : Affine) (env : List ℤ) (x : ℝ) : ℝ :=
  (a.intercept.eval env : ℝ) + (a.slope.eval env : ℝ) *
    (match a.coord with | .physical => x | .reciprocal => x⁻¹)

/-- The endpoint offset is measured in the physical denominator n or p. -/
noncomputable def Affine.disc (a : Affine) (env : List ℤ) (n p : ℕ) : ℝ :=
  match a.coord with
  | .physical =>
      (a.intercept.eval env : ℝ) + (a.slope.eval env : ℝ) * ((p : ℝ) / n) +
        (a.offset.eval env : ℝ) / n
  | .reciprocal =>
      (a.intercept.eval env : ℝ) + (a.slope.eval env : ℝ) * ((n : ℝ) / p) +
        (a.offset.eval env : ℝ) / p

/-- Residue widths use the reciprocal coordinate only. -/
structure ReciprocalAffine where
  intercept : Coeff
  slope : Coeff
  offset : Coeff := ⟨0, .constant 1⟩
  deriving Repr

def ReciprocalAffine.toAffine (a : ReciprocalAffine) : Affine :=
  ⟨.reciprocal, a.intercept, a.slope, a.offset⟩

noncomputable def ReciprocalAffine.cont (a : ReciprocalAffine) (env : List ℤ) (x : ℝ) : ℝ :=
  a.toAffine.cont env x

noncomputable def ReciprocalAffine.disc (a : ReciprocalAffine) (env : List ℤ) (n p : ℕ) : ℝ :=
  a.toAffine.disc env n p

/-- Floors produce integer indices. Fixed-modulus residues and ceilings are derived forms. -/
inductive IExpr where
  | coefficient (c : ICoeff)
  | floor (a : Affine)
  | add (a b : IExpr)
  | neg (a : IExpr)
  | mul (a b : IExpr)
  | mod (a : IExpr) (modulus : ℕ)
  deriving Repr

noncomputable def IExpr.cont (env : List ℤ) (x : ℝ) : IExpr → ℤ
  | .coefficient c => c.eval env
  | .floor a => ⌊a.cont env x⌋
  | .add a b => a.cont env x + b.cont env x
  | .neg a => -a.cont env x
  | .mul a b => a.cont env x * b.cont env x
  | .mod a m => a.cont env x % m

noncomputable def IExpr.disc (env : List ℤ) (n p : ℕ) : IExpr → ℤ
  | .coefficient c => c.eval env
  | .floor a => ⌊a.disc env n p⌋
  | .add a b => a.disc env n p + b.disc env n p
  | .neg a => -a.disc env n p
  | .mul a b => a.disc env n p * b.disc env n p
  | .mod a m => a.disc env n p % m

inductive Guard where
  | affine (a : Affine) (strict : Bool)
  | integer (a b : IExpr) (strict : Bool)
  | and (a b : Guard)
  | or (a b : Guard)
  | not (a : Guard)
  deriving Repr

noncomputable def Guard.cont (env : List ℤ) (x : ℝ) : Guard → Prop
  | .affine a strict => if strict then 0 < a.cont env x else 0 ≤ a.cont env x
  | .integer a b strict => if strict then a.cont env x < b.cont env x else a.cont env x ≤ b.cont env x
  | .and a b => a.cont env x ∧ b.cont env x
  | .or a b => a.cont env x ∨ b.cont env x
  | .not a => ¬ a.cont env x

noncomputable def Guard.disc (env : List ℤ) (n p : ℕ) : Guard → Prop
  | .affine a strict => if strict then 0 < a.disc env n p else 0 ≤ a.disc env n p
  | .integer a b strict => if strict then a.disc env n p < b.disc env n p else a.disc env n p ≤ b.disc env n p
  | .and a b => a.disc env n p ∧ b.disc env n p
  | .or a b => a.disc env n p ∨ b.disc env n p
  | .not a => ¬ a.disc env n p

end GuardedDensity

open GuardedDensity

/-- Guarded physical prices. A bound index is added to the environment at depth zero. -/
inductive GExpr where
  | affine (intercept slope : Coeff) (offset : Coeff := ⟨0, .constant 1⟩)
  | integer (a : IExpr)
  | add (a b : GExpr)
  | scale (c : ℚ) (a : GExpr)
  | indexScale (c : ICoeff) (a : GExpr)
  | choose (guard : Guard) (yes no : GExpr)
  | min (a b : GExpr)
  | max (a b : GExpr)
  | sum (lower upper : IExpr) (body : GExpr)
  | labels (order : List ℤ) (body : GExpr)
  /-- Physical width x times the fractional part of a reciprocal affine form. -/
  | residue (a : ReciprocalAffine)
  deriving Repr

namespace GExpr

def indices (lo hi : ℤ) : List ℤ :=
  (List.range (hi + 1 - lo).toNat).map fun i : ℕ => lo + (i : ℤ)

noncomputable def contAt (env : List ℤ) (x : ℝ) : GExpr → ℝ
  | .affine a b _ => (a.eval env : ℝ) + (b.eval env : ℝ) * x
  | .integer a => a.cont env x
  | .add a b => a.contAt env x + b.contAt env x
  | .scale c a => (c : ℝ) * a.contAt env x
  | .indexScale c a => (c.eval env : ℝ) * a.contAt env x
  | .choose g a b => by classical exact if g.cont env x then a.contAt env x else b.contAt env x
  | .min a b => Min.min (a.contAt env x) (b.contAt env x)
  | .max a b => Max.max (a.contAt env x) (b.contAt env x)
  | .sum lo hi body =>
      ((indices (lo.cont env x) (hi.cont env x)).map fun i => body.contAt (i :: env) x).sum
  | .labels order body => (order.map fun i => body.contAt (i :: env) x).sum
  | .residue a => x * (a.cont env x - ⌊a.cont env x⌋)

noncomputable def discAt (env : List ℤ) (n p : ℕ) : GExpr → ℝ
  | .affine a b offset => (a.eval env : ℝ) * n + (b.eval env : ℝ) * p + (offset.eval env : ℝ)
  | .integer a => (n : ℝ) * a.disc env n p
  | .add a b => a.discAt env n p + b.discAt env n p
  | .scale c a => (c : ℝ) * a.discAt env n p
  | .indexScale c a => (c.eval env : ℝ) * a.discAt env n p
  | .choose g a b => by classical exact if g.disc env n p then a.discAt env n p else b.discAt env n p
  | .min a b => Min.min (a.discAt env n p) (b.discAt env n p)
  | .max a b => Max.max (a.discAt env n p) (b.discAt env n p)
  | .sum lo hi body =>
      ((indices (lo.disc env n p) (hi.disc env n p)).map fun i => body.discAt (i :: env) n p).sum
  | .labels order body => (order.map fun i => body.discAt (i :: env) n p).sum
  | .residue a => (p : ℝ) * (a.disc env n p - ⌊a.disc env n p⌋)

noncomputable def cont (E : GExpr) (x : ℝ) : ℝ := E.contAt [] x

noncomputable def disc (E : GExpr) (n p : ℕ) : ℝ := E.discAt [] n p

end GExpr

end CatalanCore.Uniform.Content.Generic.UR

