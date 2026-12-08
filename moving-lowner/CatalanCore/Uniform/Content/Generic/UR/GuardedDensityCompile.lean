module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR
namespace GuardedDensity

/-- A branch carries the conjunction selecting it and its frozen value. -/
structure Piece (α : Type) where
  guards : List RootAtom
  value : α

namespace Piece

def map {α β : Type} (f : α → β) (p : Piece α) : Piece β :=
  ⟨p.guards, f p.value⟩

def pair {α β γ : Type} (f : α → β → γ)
    (as : List (Piece α)) (bs : List (Piece β)) : List (Piece γ) :=
  as.flatMap fun a => bs.map fun b => ⟨a.guards ++ b.guards, f a.value b.value⟩

end Piece

/-- Negating an atom also reverses which side owns its zero. -/
def negateAtom (a : RootAtom) : RootAtom :=
  ⟨-a.slope, -a.intercept, !a.strict⟩

/-- On x>0, a reciprocal comparison is multiplied by x. -/
def Affine.threshold (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool) : RootAtom :=
  match a.coord with
  | .physical => ⟨a.slope.eval env, a.intercept.eval env - k, strict⟩
  | .reciprocal => ⟨a.intercept.eval env - k, a.slope.eval env, strict⟩

/-- The compact index bound enumerates floor values; it is not a crossing sort. -/
def floorPieces (B : ℕ) (env : List ℤ) (a : Affine) : List (Piece ℤ) :=
  (GExpr.indices (-(B : ℤ)) B).map fun k =>
    ⟨[a.threshold env k false, negateAtom (a.threshold env (k + 1) false)], k⟩

def IExpr.compile (B : ℕ) (env : List ℤ) : IExpr → List (Piece ℤ)
  | .coefficient c => [⟨[], c.eval env⟩]
  | .floor a => floorPieces B env a
  | .add a b => Piece.pair (· + ·) (a.compile B env) (b.compile B env)
  | .neg a => (a.compile B env).map (Piece.map (- ·))
  | .mul a b => Piece.pair (· * ·) (a.compile B env) (b.compile B env)
  | .mod a m => (a.compile B env).map (Piece.map (· % (m : ℤ)))

/-- Disjoint conjunction alternatives for a prescribed Boolean outcome. -/
def Guard.compile (B : ℕ) (env : List ℤ) : Guard → Bool → List (List RootAtom)
  | .affine a strict, outcome =>
      let g := a.threshold env 0 strict
      [[if outcome then g else negateAtom g]]
  | .integer a b strict, outcome =>
      (Piece.pair (fun z w => if strict then decide (z < w) else decide (z ≤ w))
        (a.compile B env) (b.compile B env)).filterMap fun p =>
          if p.value = outcome then some p.guards else none
  | .and a b, true =>
      (a.compile B env true).flatMap fun ga => (b.compile B env true).map (ga ++ ·)
  | .and a b, false =>
      a.compile B env false ++
        (a.compile B env true).flatMap fun ga => (b.compile B env false).map (ga ++ ·)
  | .or a b, true =>
      a.compile B env true ++
        (a.compile B env false).flatMap fun ga => (b.compile B env true).map (ga ++ ·)
  | .or a b, false =>
      (a.compile B env false).flatMap fun ga => (b.compile B env false).map (ga ++ ·)
  | .not a, outcome => a.compile B env (!outcome)

def addForms (a b : Form) : Form := ⟨a.u + b.u, a.v + b.v⟩

def scaleForm (c : ℚ) (a : Form) : Form := ⟨c * a.u, c * a.v⟩

def zeroPieces : List (Piece Form) := [⟨[], ⟨0, 0⟩⟩]

def attachGuards (gs : List (List RootAtom)) (ps : List (Piece Form)) : List (Piece Form) :=
  gs.flatMap fun g => ps.map fun p => ⟨g ++ p.guards, p.value⟩

/-- Compare two frozen affine payloads, assigning a tie to the left payload. -/
def extremumPieces (isMin : Bool) (as bs : List (Piece Form)) : List (Piece Form) :=
  as.flatMap fun a => bs.flatMap fun b =>
    let delta : RootAtom := if isMin
      then ⟨b.value.v - a.value.v, b.value.u - a.value.u, false⟩
      else ⟨a.value.v - b.value.v, a.value.u - b.value.u, false⟩
    [⟨a.guards ++ b.guards ++ [delta], a.value⟩,
     ⟨a.guards ++ b.guards ++ [negateAtom delta], b.value⟩]

end GuardedDensity

open GuardedDensity

/-- The bounded head compiler freezes floor values and bound indices on each branch.
Its correctness will use the compact active-floor bound; no tail is synthesized. -/
def GExpr.compileAt (B : ℕ) (env : List ℤ) : GExpr → List (Piece Form)
  | .affine a b _ => [⟨[], ⟨a.eval env, b.eval env⟩⟩]
  | .integer a => (a.compile B env).map (Piece.map fun k : ℤ => ⟨(k : ℚ), 0⟩)
  | .add a b => Piece.pair addForms (a.compileAt B env) (b.compileAt B env)
  | .scale c a => (a.compileAt B env).map (Piece.map (scaleForm c))
  | .indexScale c a => (a.compileAt B env).map (Piece.map (scaleForm (c.eval env)))
  | .choose g a b =>
      attachGuards (g.compile B env true) (a.compileAt B env) ++
        attachGuards (g.compile B env false) (b.compileAt B env)
  | .min a b => extremumPieces true (a.compileAt B env) (b.compileAt B env)
  | .max a b => extremumPieces false (a.compileAt B env) (b.compileAt B env)
  | .sum lo hi body =>
      (Piece.pair (fun l h => (l, h)) (lo.compile B env) (hi.compile B env)).flatMap fun p =>
        let terms := (GExpr.indices p.value.1 p.value.2).foldl
          (fun acc i => Piece.pair addForms acc (body.compileAt B (i :: env))) zeroPieces
        terms.map fun q => ⟨p.guards ++ q.guards, q.value⟩
  | .labels order body => order.foldl
      (fun acc i => Piece.pair addForms acc (body.compileAt B (i :: env))) zeroPieces
  | .residue a => (floorPieces B env a.toAffine).map fun p =>
      ⟨p.guards, ⟨a.slope.eval env, a.intercept.eval env - p.value⟩⟩

def GExpr.compile (B : ℕ) (E : GExpr) : List GuardedAffineTerm :=
  (E.compileAt B []).map fun p => ⟨p.guards, p.value⟩

/-- Change only the guard coordinate: the payload remains affine in physical x. -/
def GuardedDensity.reciprocalAtom (g : RootAtom) : RootAtom :=
  ⟨g.intercept, g.slope, g.strict⟩

/-- Generic A receives the bounded head in reciprocal guard coordinates. -/
def GExpr.compileReciprocal (B : ℕ) (E : GExpr) : List GuardedAffineTerm :=
  (E.compile B).map fun t => ⟨t.guards.map reciprocalAtom, t.form⟩

end CatalanCore.Uniform.Content.Generic.UR
