module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseManifest
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTaylor
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePoles
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsEndpoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseOrdered

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open SolveAux NumbersAlgebra.PhaseChain

inductive Region where
  | left | unit | node | right
  deriving DecidableEq

def Region.baseline : Region → ℚ
  | .unit => 2
  | .node => 3/2
  | _ => 1

structure GapSample where
  point : ℚ
  region : Region
  left : Bool

def bandLeft {v : ℕ} (f : AlgebraicFamily v) (old : Bool) : Scalar v :=
  if old then f.coordinates.oldLeft else f.coordinates.probeLeft
def bandRight {v : ℕ} (f : AlgebraicFamily v) (old : Bool) : Scalar v :=
  if old then f.coordinates.oldR else f.coordinates.probeR

inductive Block (v : ℕ) where
  | charge (point : ℚ) (multiplicity : ℕ) (pole : Bool) (factor : List ℚ) (roots : List Bool)
  | ordinary (point : Scalar v) (nodes : List Bool)
  | band (old : Bool) (anchor : ℤ) (upward upper : Bool) (sample : ℚ)
      (roots nodes endNodes : List Bool)

def Block.range {v : ℕ} (f : AlgebraicFamily v) : Block v → Scalar v × Scalar v
  | .charge a .. => (.const a,.const a)
  | .ordinary a .. => (a,a)
  | .band old .. => (bandLeft f old,bandRight f old)

def Block.event {v : ℕ} (f : AlgebraicFamily v) : Block v → Event
  | .charge _ m pole .. => .charge m pole
  | .ordinary .. => .ordinary
  | .band old a up top .. =>
      let A : ℚ := if old then 1 else 2
      .band a up top A (!old || !f.coordinates.selectedRight) A A
        (old && f.coordinates.selectedRight) false old f.coordinates.selectedRight

def Block.hasBand {v : ℕ} (old : Bool) : Block v → Bool
  | .band b .. => decide (b=old)
  | _ => false

def GapSample.check {v : ℕ} (f : AlgebraicFamily v) (q : GapSample) (lo hi : Fin v→ℚ) : Bool :=
  let t : Scalar v := .const q.point
  let region := match q.region with
    | .left => Signs.scalarCheck .positive (.neg t) lo hi
    | .unit => Signs.scalarCheck .positive t lo hi &&
        Signs.scalarCheck .positive (.add (.const 1) (.neg t)) lo hi
    | .node => Signs.scalarCheck .positive (.add t (.const (-1))) lo hi &&
        Signs.scalarCheck .positive (.add (.const f.endpoint) (.neg t)) lo hi
    | .right => Signs.scalarCheck .positive (.add t (.const (-f.endpoint))) lo hi
  region && Signs.scalarCheck .positive
    (if q.left then .add (junctionExpression f) (.neg t) else .add t (.neg (junctionExpression f))) lo hi

def Block.check {v : ℕ} (f : AlgebraicFamily v) (lo hi : Fin v→ℚ) : Block v → Bool
  | .charge a m pole R rs => factorCheck f a m R && Signs.chargeCheck f (.const a) rs pole lo hi
  | .ordinary a ns => Signs.rootCheck a [.const 1,.const f.endpoint] ns lo hi &&
      Signs.scalarCheck .nonzero (Signs.pExpression f a) lo hi
  | .band old a up top t rs ns es =>
      (if old then f.coordinates.oldBand else f.coordinates.openedProbe) &&
      Signs.scalarCheck .positive (.add (.const t) (.neg (bandLeft f old))) lo hi &&
      Signs.scalarCheck .positive (.add (bandRight f old) (.const (-t))) lo hi &&
      Signs.sineCheck f (.const t) rs ns a up lo hi &&
      Signs.parityCheck f (bandRight f old) es (stripLower a up) (!top) lo hi

structure Table (v : ℕ) where
  blocks : List (Block v)
  labels : Fin (blocks.length+1) → ℤ
  samples : Fin (blocks.length+1) → GapSample

def Table.ranges {v : ℕ} (T : Table v) (f : AlgebraicFamily v) : List (Scalar v × Scalar v) :=
  T.blocks.map (Block.range f)

noncomputable def Table.realBlocks {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (x : Fin v→ℝ) : List (ℝ × ℝ) :=
  (T.ranges f).map (fun iv => (iv.1.eval x,iv.2.eval x))

def Table.plan {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (lo hi : Fin v→ℚ) : Plan T.blocks.length where
  events := fun i => (T.blocks.get i).event f
  labels := T.labels
  baselines := fun i => (T.samples i).region.baseline
  left := fun i => (T.samples i).left
  taylorBoxes := taylorBoxes f.numerator lo hi

def Table.orderCheck {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (lo hi : Fin v→ℚ) : Bool :=
  (List.finRange T.blocks.length).all (fun i =>
    (List.finRange T.blocks.length).all (fun j => if i< j then Signs.scalarCheck .positive
      (.add ((T.blocks.get j).range f).1 (.neg ((T.blocks.get i).range f).2)) lo hi else true)) &&
  (List.finRange (T.blocks.length+1)).all (fun i =>
    (List.finRange T.blocks.length).all (fun j => Signs.scalarCheck .positive
      (if j.val< i.val then .add (.const (T.samples i).point) (.neg ((T.blocks.get j).range f).2)
        else .add ((T.blocks.get j).range f).1 (.const (-(T.samples i).point))) lo hi))

/-- A single row receipt includes all coordinate, polynomial, sign, Taylor,
integer-label, parity, density and marking tests. -/
def Table.check {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (lo hi : Fin v→ℚ) : Bool :=
  f.coordinates.check lo hi && decide (1≤ f.endpoint) && manifestCheck f (T.ranges f) &&
    T.orderCheck f lo hi && T.blocks.all (Block.check f lo hi) &&
    (List.finRange (T.blocks.length+1)).all (fun i => (T.samples i).check f lo hi) &&
    (if f.coordinates.oldBand then T.blocks.any (Block.hasBand true) else true) &&
    (if f.coordinates.openedProbe then T.blocks.any (Block.hasBand false) else true) &&
    (T.plan f lo hi).check

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
