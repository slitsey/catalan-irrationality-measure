module

public import CatalanCore.Uniform.Content.Machine.HeadCompile
public import CatalanCore.Uniform.Content.Machine.TailEmit
public import CatalanCore.Uniform.Content.Machine.SharedBounds
import all CatalanCore.Uniform.Content.Machine.SharedBounds

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

namespace GExpr.SparseCompile

/-- Runtime records contain only actual affine inputs, never generated partitions. -/
private inductive Item where
  | affine (value : Form)
  | interval (lower upper : ℚ) (value : Form)

private structure Packet where
  items : List Item
  period : ℕ

private def closedIndex? : ICoeff → Option ℤ
  | .constant z => some z
  | .index _ => none
  | .add a b => do
      let x ← closedIndex? a
      let y ← closedIndex? b
      pure (x+y)
  | .mul a b => do
      let x ← closedIndex? a
      let y ← closedIndex? b
      pure (x*y)

private def closedCoeff? (c : Coeff) : Option ℚ := do
  let z ← closedIndex? c.index
  if z=1 then pure c.factor
  else if z=0 then pure 0
  else pure (c.factor*(z : ℚ))

private def closedInteger? : IExpr → Option ℤ
  | .coefficient c => closedIndex? c
  | .floor _ => none
  | .add a b => do
      let x ← closedInteger? a
      let y ← closedInteger? b
      pure (x+y)
  | .neg a => do
      let x ← closedInteger? a
      pure (-x)
  | .mul a b => do
      let x ← closedInteger? a
      let y ← closedInteger? b
      pure (x*y)
  | .mod a m => do
      let x ← closedInteger? a
      pure (x % (m : ℤ))

private def closedGuard? : Guard → Option Bool
  | .affine _ _ => none
  | .integer a b strict => do
      let x ← closedInteger? a
      let y ← closedInteger? b
      pure (if strict then decide (x<y) else decide (x≤y))
  | .and a b => do
      let x ← closedGuard? a
      let y ← closedGuard? b
      pure (x && y)
  | .or a b => do
      let x ← closedGuard? a
      let y ← closedGuard? b
      pure (x || y)
  | .not a => do
      let x ← closedGuard? a
      pure (!x)

private def closedForm? (a b : Coeff) : Option Form := do
  let x ← closedCoeff? a
  let y ← closedCoeff? b
  pure ⟨x,y⟩

/-- Recognize the two physical interval atoms by their coefficients, on every input. -/
private def window? : Guard → Option (ℚ × ℚ)
  | .and (.affine ⟨.physical,a,b,_⟩ true)
      (.affine ⟨.physical,c,d,_⟩ true) => do
      let l ← closedCoeff? a
      let ls ← closedCoeff? b
      let r ← closedCoeff? c
      let rs ← closedCoeff? d
      if ls=1 ∧ rs=(-1) then pure (-l,r) else none
  | _ => none

private def scaleForm (q : ℚ) (f : Form) : Form :=
  if q=1 then f else ⟨q*f.u,q*f.v⟩

private def pushAffine (f : Form) (acc : List Item) : List Item :=
  if f.u=0 ∧ f.v=0 then acc else .affine f :: acc

/-- The accumulator makes both associations of an additive tree linear.
A zero interval payload still retains its guard obligations for the tail. -/
private def collect (q : ℚ) : GExpr → List Item → Option (List Item)
  | .affine a b _, acc => do
      let f ← closedForm? a b
      pure (pushAffine (scaleForm q f) acc)
  | .integer a, acc => do
      let z ← closedInteger? a
      pure (pushAffine (scaleForm q ⟨(z : ℚ),0⟩) acc)
  | .add a b, acc => do
      let rest ← collect q b acc
      collect q a rest
  | .scale c a, acc => collect (q*c) a acc
  | .indexScale c a, acc => do
      let z ← closedIndex? c
      collect (q*(z : ℚ)) a acc
  | .choose g a b, acc =>
      match closedGuard? g with
      | some true => collect q a acc
      | some false => collect q b acc
      | none => do
          let (l,r) ← window? g
          match a,b with
          | .affine av bv _, .affine az bz _ => do
              let value ← closedForm? av bv
              let alternate ← closedForm? az bz
              if alternate.u=0 ∧ alternate.v=0 then
                pure (.interval l r (scaleForm q value) :: acc)
              else none
          | _,_ => none
  | .min _ _, _ | .max _ _, _ | .sum _ _ _, _ | .labels _ _, _ | .residue _, _ => none
termination_by structural E => E -- kernel-ok: explicit structural recursion on GExpr

private def readPacket? (E : GExpr) : Option Packet := do
  let items ← collect 1 E []
  pure ⟨items,TailCompiler.scorePeriod E⟩

private def Item.head : Item → GuardedAffineTerm
  | .affine f => ⟨[],f⟩
  | .interval l r f => ⟨[⟨1,-l,true⟩,⟨-1,r,true⟩],f⟩

private def Packet.head (packet : Packet) (X U : ℚ) : List GuardedAffineTerm :=
  if 0<U ∧ 1/U<X then packet.items.map Item.head else []

private def lowerDecision? (bound l : ℚ) : Option Bool :=
  if l≤0 then some true else if bound≤l then some false else none

private def upperDecision? (bound r : ℚ) : Option Bool :=
  if r≤0 then some false else if bound≤r then some true else none

private def addForm (a b : Form) : Form := ⟨a.u+b.u,a.v+b.v⟩

private def tailFold (bound : ℚ) : List Item → Form → Option Form
  | [], value => some value
  | .affine f :: rest, value => tailFold bound rest (addForm value f)
  | .interval l r f :: rest, value => do
      let lower ← lowerDecision? bound l
      let upper ← upperDecision? bound r
      tailFold bound rest (if lower && upper then addForm value f else value)

private def Packet.tailCandidate? (packet : Packet) (X : ℚ) :
    Option (ℚ × ℚ × List RootTailTerm) := do
  let P : ℚ := (Max.max 1 packet.period : ℕ)
  let U := Max.max P (1/X)
  let f ← tailFold (1/U) packet.items ⟨0,0⟩
  let xs := TailCompiler.onePiece (⟨U,U+P⟩ : TailCompiler.Span)
    (⟨TailCompiler.Poly.const f.u,TailCompiler.Poly.const f.v⟩ : TailCompiler.Score)
  if TailCompiler.checkCover (U+P) U xs then
    let terms ← TailCompiler.traverse (TailCompiler.checkLeaf P) xs
    pure (U,P,terms)
  else none

end GExpr.SparseCompile

namespace GExpr.ChartCompile

private structure Row where
  interval : GuardedAffineInterval
  lowerKey : RootFraction
  upperKey : RootFraction

private def Row.ofInterval (t : GuardedAffineInterval) : Row :=
  ⟨t,RootFraction.ofRat t.lower,RootFraction.ofRat t.upper⟩

private def Row.run (r : Row) : HeadCompile.Run Form :=
  ⟨r.interval.lower,r.interval.upper,⟨r.interval.intercept,r.interval.slope⟩⟩

private def leLower (a b : Row) : Bool := !b.lowerKey.lt a.lowerKey

private def disjointFrom (prior : RootFraction) : List Row → Bool
  | [] => true
  | r::rs => (!r.lowerKey.lt prior) && disjointFrom r.upperKey rs

private def disjoint : List Row → Bool
  | [] => true
  | r::rs => disjointFrom r.upperKey rs

/-- All comparisons in this structural band emitter use the once-built integer keys. -/
private def fill (right : ℚ) (rightKey : RootFraction) (cursor : ℚ)
    (cursorKey : RootFraction) : List Row → List (HeadCompile.Run Form)
  | [] => if cursorKey.lt rightKey then [⟨cursor,right,⟨0,0⟩⟩] else []
  | r::rs =>
      let rest := r.run :: fill right rightKey r.interval.upper r.upperKey rs
      if cursorKey.lt r.lowerKey then ⟨cursor,r.interval.lower,⟨0,0⟩⟩::rest else rest

end GExpr.ChartCompile

namespace GExpr.ChartEvents

private structure Event where
  point : ℚ
  key : RootFraction
  du : ℤ
  dv : ℤ
  key_coherent : key=RootFraction.ofRat point

private def Event.form (D : ℕ) (e : Event) : Form :=
  ⟨(e.du:ℚ)/(D:ℚ),(e.dv:ℚ)/(D:ℚ)⟩

private def payload (D : ℕ) (u v : ℤ) : Form :=
  ⟨(u:ℚ)/(D:ℚ),(v:ℚ)/(D:ℚ)⟩

private def leEvent (a b : Event) : Bool := !b.key.lt a.key

private def denominator (rs : List GExpr.ChartCompile.Row) : ℕ :=
  rs.foldl (fun D r => Nat.lcm (Nat.lcm D r.interval.intercept.den) r.interval.slope.den) 1

/-- Coefficients are scaled once per actual interval, before the integer sweep. -/

private def events (D : ℕ) (rs : List GExpr.ChartCompile.Row)
    (hgood : ∀ r ∈ rs, r.lowerKey=RootFraction.ofRat r.interval.lower ∧
      r.upperKey=RootFraction.ofRat r.interval.upper) : List Event :=
  match rs with
  | [] => []
  | r::rs =>
      let u := r.interval.intercept.num * (D / r.interval.intercept.den : ℕ)
      let v := r.interval.slope.num * (D / r.interval.slope.den : ℕ)
      ⟨r.interval.lower,r.lowerKey,u,v,(hgood r List.mem_cons_self).1⟩::
        ⟨r.interval.upper,r.upperKey,-u,-v,(hgood r List.mem_cons_self).2⟩::
        events D rs (fun a ha => hgood a (List.mem_cons_of_mem _ ha))

/-- Integer coefficient totals are updated once at each event. Equal endpoints emit no band. -/

private def sweep (D : ℕ) (right : ℚ) (rightKey : RootFraction)
    (cursor : ℚ) (cursorKey : RootFraction) (u v : ℤ) :
    List Event → List (HeadCompile.Run Form)
  | [] => if cursorKey.lt rightKey then [⟨cursor,right,payload D u v⟩] else []
  | e::es =>
      let rest := sweep D right rightKey e.point e.key (u+e.du) (v+e.dv) es
      if cursorKey.lt e.key then ⟨cursor,e.point,payload D u v⟩::rest else rest

private def chart (lo hi : ℚ) (rows : List GExpr.ChartCompile.Row)
    (hgood : ∀ r ∈ rows, r.lowerKey=RootFraction.ofRat r.interval.lower ∧
      r.upperKey=RootFraction.ofRat r.interval.upper) : List (HeadCompile.Run Form) :=
  let D := denominator rows
  let es := events D rows hgood
  let sorted := CatalanCore.Uniform.Content.BankShared.Check.sortFuel leEvent es.length es
  sweep D hi (RootFraction.ofRat hi) lo (RootFraction.ofRat lo) 0 0 sorted

end GExpr.ChartEvents

namespace GExpr.ChartCompile

/-- Materialize the actual closed affine block, with one chart shared under extrema. -/
private def block? (lo hi : ℚ) (E : GExpr) : Option (List (HeadCompile.Run Form)) := do
  let items ← GExpr.SparseCompile.collect 1 E []
  let intervals := guardedAffineEmit lo hi (items.map GExpr.SparseCompile.Item.head)
  let rows := intervals.map Row.ofInterval
  let sorted := CatalanCore.Uniform.Content.BankShared.Check.sortFuel leLower rows.length rows
  if disjoint sorted then
    pure (fill hi (RootFraction.ofRat hi) lo (RootFraction.ofRat lo) sorted)
  else pure (GExpr.ChartEvents.chart lo hi rows (by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl,rfl⟩))

private def compileAt (skip : Bool) (env : List ℤ) (lo hi : ℚ) (E : GExpr) : List (HeadCompile.Run Form) :=
  match (if skip then none else block? lo hi E) with
  | some rows => rows
  | none => match E with
    | .affine a b _ => HeadCompile.single lo hi ⟨a.eval env,b.eval env⟩
    | .integer a => (HeadCompile.Kernel.integerRuns env lo hi a).map
        (HeadCompile.Run.map fun k : ℤ => ⟨(k:ℚ),0⟩)
    | .add a b => HeadCompile.Run.overlay GuardedDensity.addForms
        (compileAt false env lo hi a) (compileAt false env lo hi b)
    | .scale c a => (compileAt false env lo hi a).map (HeadCompile.Run.map (GuardedDensity.scaleForm c))
    | .indexScale c a => (compileAt false env lo hi a).map
        (HeadCompile.Run.map (GuardedDensity.scaleForm (c.eval env)))
    | .choose g a b =>
        (HeadCompile.Kernel.guardRuns env lo hi g).flatMap fun p =>
          if p.value then compileAt false env p.lower p.upper a else compileAt false env p.lower p.upper b
    | .min a b => HeadCompile.extrema true (compileAt false env lo hi a) (compileAt false env lo hi b)
    | .max a b => HeadCompile.extrema false (compileAt false env lo hi a) (compileAt false env lo hi b)
    | .sum l h body => (GExpr.SharedBounds.bounds env lo hi l h).flatMap fun p =>
        if p.value.1=p.value.2 then compileAt false (p.value.1::env) p.lower p.upper body
        else (GExpr.indices p.value.1 p.value.2).foldl
          (fun acc i => HeadCompile.Run.overlay GuardedDensity.addForms acc
            (compileAt false (i::env) p.lower p.upper body)) (HeadCompile.single p.lower p.upper ⟨0,0⟩)
    | .labels order body => order.foldl
        (fun acc i => HeadCompile.Run.overlay GuardedDensity.addForms acc (compileAt false (i::env) lo hi body))
        (HeadCompile.single lo hi ⟨0,0⟩)
    | .residue a => (HeadCompile.Kernel.floorRuns env lo hi a.toAffine).map
        (HeadCompile.Run.map fun k : ℤ => ⟨a.slope.eval env,a.intercept.eval env-(k:ℚ)⟩)
termination_by structural E -- kernel-ok: structural recursion on the input score syntax

end GExpr.ChartCompile

private def GExpr.ChartCompile.head (E : GExpr) (X U : ℚ) (skip : Bool) : List GuardedAffineTerm :=
  if 0<U ∧ 1/U<X then
    (GExpr.ChartCompile.compileAt skip [] (1/U) X E).map GExpr.HeadCompile.term
  else []

end CatalanCore.Uniform.Content.Generic.UR
