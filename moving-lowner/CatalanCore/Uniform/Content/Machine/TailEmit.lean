module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityAETail

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

namespace TailCompiler

/-- Coordinates of an open reciprocal interval in one period. -/
structure Span where
  lower : ℚ
  upper : ℚ

structure Piece (α : Type) where
  span : Span
  value : α

abbrev Series (α : Type) := List (Piece α)

def onePiece {α : Type} (s : Span) (a : α) : Series α := [⟨s,a⟩]

def mapPieces {α β : Type} (f : α → β) (xs : Series α) : Series β :=
  xs.map fun x => ⟨x.span,f x.value⟩

def traverse {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a::as => do
    let b ← f a
    let bs ← traverse f as
    pure (b::bs)

def Span.contains (outer inner : Span) : Bool :=
  decide (outer.lower ≤ inner.lower ∧ inner.upper ≤ outer.upper)

def refinePieces {α β : Type} (f : Span → α → Option (Series β)) (xs : Series α) :
    Option (Series β) :=
  (traverse (fun x => do
    let ys ← f x.span x.value
    if ys.all (fun y => x.span.contains y.span) then some ys else none) xs).map List.flatten

/-- One live interval is walked against the ordered right-hand intervals.
The returned suffix starts at the first interval that can survive another left endpoint. -/
def overlayRow {α β : Type} (x : Piece α) :
    Series β → Series (α × β) × Series β
  | [] => ([],[])
  | y::ys =>
    if y.span.upper ≤ x.span.lower then overlayRow x ys
    else if x.span.upper ≤ y.span.lower then ([],y::ys)
    else
      let s : Span := ⟨max x.span.lower y.span.lower,min x.span.upper y.span.upper⟩
      let z : Piece (α × β) := ⟨s,x.value,y.value⟩
      if x.span.upper < y.span.upper then ([z],y::ys)
      else if x.span.upper = y.span.upper then ([z],ys)
      else
        let (out,rest) := overlayRow x ys
        (z::out,rest)

/-- Intersect two ordered open partitions in one merge. -/
def overlay {α β : Type} : Series α → Series β → Series (α × β)
  | [],_ => []
  | x::xs,ys =>
    let (out,rest) := overlayRow x ys
    out++overlay xs rest

def insertSeam (x : ℚ) : List ℚ → List ℚ
  | [] => [x]
  | y::ys => if x < y then x::y::ys else if x=y then y::ys else y::insertSeam x ys

def betweenSeams : List ℚ → List Span
  | l::r::rest => ⟨l,r⟩::betweenSeams (r::rest)
  | _ => []

/-- A quadratic in the nonnegative integral period index. -/
structure Poly where
  c : ℚ
  l : ℚ
  q : ℚ

def Poly.zero : Poly := ⟨0,0,0⟩
def Poly.const (x : ℚ) : Poly := ⟨x,0,0⟩
def Poly.add (a b : Poly) : Poly := ⟨a.c+b.c,a.l+b.l,a.q+b.q⟩
def Poly.scale (x : ℚ) (a : Poly) : Poly := ⟨x*a.c,x*a.l,x*a.q⟩
def Poly.sub (a b : Poly) : Poly := a.add (b.scale (-1))

def Poly.mul (a b : Poly) : Option Poly :=
  if a.l*b.q+a.q*b.l=0 ∧ a.q*b.q=0 then
    some ⟨a.c*b.c,a.c*b.l+a.l*b.c,a.c*b.q+a.l*b.l+a.q*b.c⟩
  else none

def Poly.isConstant (a : Poly) : Bool := a.l==0 && a.q==0

def readInt (x : ℚ) : Option ℤ :=
  if x=(x.num:ℚ) then some x.num else none

/-- The base digit and translation of an integer floor or bound. -/
def Poly.readShift (a : Poly) : Option (ℤ × ℤ) := do
  if a.q≠0 then none else
    pure (←readInt a.c,←readInt a.l)

def indexPoly (env : List Poly) : ICoeff → Option Poly
  | .constant z => some (.const (z:ℚ))
  | .index i => some (env[i]?.getD Poly.zero)
  | .add a b => do pure ((←indexPoly env a).add (←indexPoly env b))
  | .mul a b => do (←indexPoly env a).mul (←indexPoly env b)

def coeffPoly (env : List Poly) (a : Coeff) : Option Poly :=
  (indexPoly env a.index).map (Poly.scale a.factor)

structure PhaseAffine where
  intercept : ℚ
  slope : ℚ

def PhaseAffine.atQ (a : PhaseAffine) (t : ℚ) : ℚ := a.intercept+a.slope*t

def PhaseAffine.seam (s : Span) (a : PhaseAffine) : Option ℚ :=
  if a.slope=0 then none else
    let v := -a.intercept/a.slope
    if s.lower < v ∧ v < s.upper then some v else none

def PhaseAffine.nonnegOver (a : PhaseAffine) (s : Span) : Bool :=
  decide (0≤a.atQ s.lower ∧ 0≤a.atQ s.upper)

def PhaseAffine.nonposOver (a : PhaseAffine) (s : Span) : Bool :=
  decide (a.atQ s.lower≤0 ∧ a.atQ s.upper≤0)

def PhaseAffine.posInside (a : PhaseAffine) (s : Span) : Bool :=
  a.nonnegOver s && decide (0<a.atQ s.lower ∨ 0<a.atQ s.upper)

def PhaseAffine.negInside (a : PhaseAffine) (s : Span) : Bool :=
  a.nonposOver s && decide (a.atQ s.lower<0 ∨ a.atQ s.upper<0)

/-- Each power of the period index has a coefficient affine in the phase.
Common coefficient signs certify the selected branch over every period. -/
structure PhaseSigns where
  constant : PhaseAffine
  linear : PhaseAffine
  quadratic : PhaseAffine
  cubic : PhaseAffine

def PhaseSigns.rows (a : PhaseSigns) : List PhaseAffine :=
  [a.constant,a.linear,a.quadratic,a.cubic]

def PhaseSigns.decision (a : PhaseSigns) (s : Span) (strict : Bool) : Option Bool :=
  if a.rows.all (fun b => b.nonnegOver s) && (!strict || a.constant.posInside s) then some true
  else if a.rows.all (fun b => b.nonposOver s) && (strict || a.constant.negInside s) then some false
  else none

def PhaseSigns.decisions (a : PhaseSigns) (s : Span) (strict : Bool) : Option (Series Bool) :=
  let roots := a.rows.filterMap (PhaseAffine.seam s)
  let bounds := s.lower :: roots.foldr insertSeam [s.upper]
  traverse (fun w => (a.decision w strict).map (fun b => ⟨w,b⟩)) (betweenSeams bounds)

structure Score where
  a : Poly
  b : Poly

def Score.zero : Score := ⟨Poly.zero,Poly.zero⟩
def Score.add (x y : Score) : Score := ⟨x.a.add y.a,x.b.add y.b⟩
def Score.scale (c : ℚ) (x : Score) : Score := ⟨x.a.scale c,x.b.scale c⟩
def Score.sub (x y : Score) : Score := x.add (y.scale (-1))

def Score.indexScale (c : Poly) (x : Score) : Option Score := do
  pure ⟨←c.mul x.a,←c.mul x.b⟩

/-- Multiply a score by the positive reciprocal coordinate P m + t. -/
def Score.signs (P : ℚ) (x : Score) : PhaseSigns :=
  ⟨⟨x.b.c,x.a.c⟩,⟨x.b.l+P*x.a.c,x.a.l⟩,
    ⟨x.b.q+P*x.a.l,x.a.q⟩,⟨P*x.a.q,0⟩⟩

def polySigns (a : Poly) : PhaseSigns :=
  ⟨⟨a.c,0⟩,⟨a.l,0⟩,⟨a.q,0⟩,⟨0,0⟩⟩

/-- A reciprocal floor has an integral period increment and a fixed base-phase slope. -/
def floorData (P : ℚ) (env : List Poly) (a : Affine) :
    Option (ℚ × ℚ × ℤ) := do
  let b ← coeffPoly env a.intercept
  let c ← coeffPoly env a.slope
  if b.q≠0 ∨ !c.isConstant then none else
    match a.coord with
    | .reciprocal => pure (b.c,c.c,←readInt (b.l+P*c.c))
    | .physical =>
      if c.c=0 then pure (b.c,0,←readInt b.l) else none

def floorPiece (s : Span) (a b : ℚ) (d k : ℤ) : Option (Piece Poly) :=
  let x := ((k:ℚ)-a)/b
  let y := ((k:ℚ)+1-a)/b
  let l := max s.lower (min x y)
  let r := min s.upper (max x y)
  if l<r then some ⟨⟨l,r⟩,⟨k,d,0⟩⟩ else none

def floorSeries (s : Span) (a b : ℚ) (d : ℤ) : Series Poly :=
  if b=0 then onePiece s ⟨⌊a⌋,d,0⟩ else
    let x := a+b*s.lower
    let y := a+b*s.upper
    let lo := ⌊min x y⌋
    let hi := ⌈max x y⌉-1
    let ks := GExpr.indices lo hi
    ((if 0<b then ks else ks.reverse).filterMap (floorPiece s a b d))

def modPoly (m : ℕ) (a : Poly) : Option Poly := do
  if m=0 then pure a else
    let (c,d) ← a.readShift
    if d%(m:ℤ)=0 then pure (.const ((c%(m:ℤ):ℤ):ℚ)) else none

def integerSeries (P : ℚ) (env : List Poly) (s : Span) : IExpr → Option (Series Poly)
  | .coefficient a => (indexPoly env a).map (onePiece s)
  | .floor a => do
    let (b,c,d) ← floorData P env a
    pure (floorSeries s b c d)
  | .add a b => do
    let xs ← integerSeries P env s a
    let ys ← integerSeries P env s b
    pure (mapPieces (fun (x,y) => x.add y) (overlay xs ys))
  | .neg a => (integerSeries P env s a).map (mapPieces (Poly.scale (-1)))
  | .mul a b => do
    let xs ← integerSeries P env s a
    let ys ← integerSeries P env s b
    refinePieces (fun w (x,y) => (x.mul y).map (onePiece w)) (overlay xs ys)
  | .mod a m => do
    let xs ← integerSeries P env s a
    refinePieces (fun w p => (modPoly m p).map (onePiece w)) xs

def guardScore (env : List Poly) (a : Affine) : Option Score := do
  let b ← coeffPoly env a.intercept
  let c ← coeffPoly env a.slope
  match a.coord with
  | .physical => pure ⟨b,c⟩
  | .reciprocal =>
    -- Here the comparison already is a polynomial with affine coefficients in the phase.
    pure ⟨c,b⟩

def guardSeries (P : ℚ) (env : List Poly) (s : Span) : Guard → Option (Series Bool)
  | .affine a strict => do
    let z ← guardScore env a
    z.signs P |>.decisions s strict
  | .integer a b strict => do
    let xs ← integerSeries P env s a
    let ys ← integerSeries P env s b
    refinePieces (fun w (x,y) => (polySigns (y.sub x)).decisions w strict) (overlay xs ys)
  | .and a b => do
    let xs ← guardSeries P env s a
    let ys ← guardSeries P env s b
    pure (mapPieces (fun (x,y) => x&&y) (overlay xs ys))
  | .or a b => do
    let xs ← guardSeries P env s a
    let ys ← guardSeries P env s b
    pure (mapPieces (fun (x,y) => x||y) (overlay xs ys))
  | .not a => (guardSeries P env s a).map (mapPieces (!·))

def sumSeries {α : Type} (s : Span) (f : α → Option (Series Score)) :
    List α → Option (Series Score)
  | [] => some (onePiece s Score.zero)
  | a::as => do
    let xs ← f a
    let ys ← sumSeries s f as
    pure (mapPieces (fun (x,y) => x.add y) (overlay xs ys))

def residueSeries (P : ℚ) (env : List Poly) (s : Span) (a : ReciprocalAffine) :
    Option (Series Score) := do
  let (b,c,d) ← floorData P env a.toAffine
  pure (mapPieces (fun p => ⟨Poly.const c,
    ⟨b-p.c,-(P*c),0⟩⟩) (floorSeries s b c d))

def chooseExtreme (P : ℚ) (s : Span) (maximum : Bool) (a b : Score) :
    Option (Series Score) :=
  (((a.sub b).signs P).decisions s false).map
    (mapPieces (fun first => if first==maximum then a else b))

/-- Compile structural row shifts on one open reciprocal period. The Option result
rejects a guard sign or a bound/index drift that changes the phase layout. -/
def scoreSeries (P : ℚ) (env : List Poly) (s : Span) : GExpr → Option (Series Score)
  | .affine a b _ => do
    pure (onePiece s ⟨←coeffPoly env a,←coeffPoly env b⟩)
  | .integer a => (integerSeries P env s a).map (mapPieces (fun p => ⟨p,Poly.zero⟩))
  | .add a b => do
    let xs ← scoreSeries P env s a
    let ys ← scoreSeries P env s b
    pure (mapPieces (fun (x,y) => x.add y) (overlay xs ys))
  | .scale c a => (scoreSeries P env s a).map (mapPieces (Score.scale c))
  | .indexScale c a => do
    let f ← indexPoly env c
    let xs ← scoreSeries P env s a
    refinePieces (fun w z => (Score.indexScale f z).map (onePiece w)) xs
  | .choose g a b => do
    let xs ← guardSeries P env s g
    refinePieces (fun w takeYes =>
      if takeYes then scoreSeries P env w a else scoreSeries P env w b) xs
  | .min a b => do
    let xs ← scoreSeries P env s a
    let ys ← scoreSeries P env s b
    refinePieces (fun w (x,y) => chooseExtreme P w false x y) (overlay xs ys)
  | .max a b => do
    let xs ← scoreSeries P env s a
    let ys ← scoreSeries P env s b
    refinePieces (fun w (x,y) => chooseExtreme P w true x y) (overlay xs ys)
  | .sum lo hi body => do
    let xs ← integerSeries P env s lo
    let ys ← integerSeries P env s hi
    refinePieces (fun w (a,b) => do
      let (l,d) ← a.readShift
      let (r,e) ← b.readShift
      if d≠e then none else
        sumSeries w (fun k : ℤ => scoreSeries P (⟨(k:ℚ),(d:ℚ),0⟩::env) w body) (GExpr.indices l r)) (overlay xs ys)
  | .labels order body =>
    sumSeries s (fun k : ℤ => scoreSeries P (Poly.const (k:ℚ)::env) s body) order
  | .residue a => residueSeries P env s a
termination_by structural E => E -- kernel-ok: explicit structural recursion on GExpr

/-- Frequencies come only from expression operands, including comparison and sum bounds. -/
def intPeriod : IExpr → ℕ
  | .coefficient _ => 1
  | .floor a => if a.coord==.reciprocal then a.slope.factor.den else 1
  | .add a b | .mul a b => (intPeriod a).lcm (intPeriod b)
  | .neg a => intPeriod a
  | .mod a m => (max 1 m)*intPeriod a

def guardPeriod : Guard → ℕ
  | .affine _ _ => 1
  | .integer a b _ => (intPeriod a).lcm (intPeriod b)
  | .and a b | .or a b => (guardPeriod a).lcm (guardPeriod b)
  | .not a => guardPeriod a

def scorePeriod : GExpr → ℕ
  | .affine _ _ _ => 1
  | .integer a => intPeriod a
  | .add a b | .min a b | .max a b => (scorePeriod a).lcm (scorePeriod b)
  | .scale _ a | .indexScale _ a => scorePeriod a
  | .choose g a b => (guardPeriod g).lcm ((scorePeriod a).lcm (scorePeriod b))
  | .sum l r body => ((intPeriod l).lcm (intPeriod r)).lcm (scorePeriod body)
  | .labels _ body => scorePeriod body
  | .residue a => a.slope.factor.den

def checkLeaf (P : ℚ) (x : Piece Score) : Option RootTailTerm :=
  let s := x.span
  let a := x.value.a
  let b := x.value.b
  let a₁ := a.l/P
  let b₂ := b.q/(P*P)
  if a.q=0 ∧ a₁+b₂=0 then
    some ⟨[⟨1,-s.lower,true⟩,⟨-1,s.upper,true⟩],⟨a.c,a₁,b.c,b.l/P,b₂⟩⟩
  else none

/-- Check that the generated spans tile the base period. Open spans omit only their seams. -/
def checkCover {α : Type} (right : ℚ) : ℚ → Series α → Bool
  | left,[] => decide (left=right)
  | left,x::xs =>
    decide (left=x.span.lower ∧ left<x.span.upper) &&
      checkCover right x.span.upper xs

end TailCompiler

/-- CS03. The expression-driven tail: `(start, period, terms)` read from the expression's own
affine terms, with a.e. agreement (not pointwise at seams). -/
def GExpr.tailEmit (E : GExpr) (X : ℚ) : Option (ℚ × ℚ × List RootTailTerm) := do
  let P : ℚ := (Max.max 1 (TailCompiler.scorePeriod E) : ℕ)
  let U := Max.max P (1/X)
  let xs ← TailCompiler.scoreSeries P [] ⟨U,U+P⟩ E
  if TailCompiler.checkCover (U+P) U xs then
    let terms ← TailCompiler.traverse (TailCompiler.checkLeaf P) xs
    pure (U,P,terms)
  else none

end CatalanCore.Uniform.Content.Generic.UR
