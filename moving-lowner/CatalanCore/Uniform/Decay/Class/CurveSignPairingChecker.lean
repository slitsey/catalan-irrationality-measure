module

public import CatalanCore.Uniform.Decay.Class.CurveSignPairingOrder
public import CatalanCore.Uniform.Decay.Class.CurveSignSectorPlan

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

inductive TraceStage
  | derivativeLocus | transverseDerivative | slopeRatioDerivative
  | slopeRatio | slope | level
  deriving DecidableEq

structure TraceStepRow where
  edge : Nat
  stage : TraceStage
  criticalEvents : Array Nat
  scalarComparisons : Array Nat
  identity : Option Nat

structure PairingStripRow where
  strip : OrderedStrip
  leftSection : Nat
  rightSection : Nat

structure PairingEqualityRow where
  firstGerm : Nat
  lastGerm : Nat
  owner : Nat
  trace : Nat

structure PairingSectorSeed (n : ℕ) extends SectorSeed n where
  sign : Sign

/-- Finite algebraic event, section, trace, and transport rows for the
pairing computation. Strip pairing is by the ordered ranks, and sector
components are computed from the actual overlap-mark indices. -/
structure PairingData where
  projectionEvents : Array Nat
  orderedSections : Array (Array Nat)
  traces : Array TraceStepRow
  algebraicReceipts : Array Nat
  seamTransports : Array Nat
  outsidePieceTransports : Array Nat
  eventComparisons : Array Nat
  nodes : Array PairingNode
  germVertex : Array Nat
  strips : Array PairingStripRow
  equalityRows : Array PairingEqualityRow
  seamRows : Array (Nat × Nat)
  pieceCount : Nat
  pieceOverlapRows : Array (Nat × Nat)
  sectorSeeds : List (PairingSectorSeed pieceCount)

def PairingData.overlapEdges (d : PairingData) : Array (Nat × Nat) :=
  (d.outsidePieceTransports.toList.filterMap (fun row => d.pieceOverlapRows[row]?)).toArray

def PairingData.overlapGraph (d : PairingData) : SimpleGraph (Fin d.pieceCount) :=
  indexedPairingGraph d.pieceCount d.overlapEdges

instance (d : PairingData) : DecidableRel d.overlapGraph.Adj :=
  inferInstanceAs (DecidableRel (indexedPairingGraph d.pieceCount d.overlapEdges).Adj)

def PairingData.stripGermEdges (d : PairingData) : List (Nat × Nat) :=
  d.strips.toList.flatMap (fun row => row.strip.leftGerms.zip row.strip.rightGerms)

def PairingData.decodeGermEdge (d : PairingData) (raw : Nat × Nat) : Option (Nat × Nat) := do
  let left ← d.germVertex[raw.1]?
  let right ← d.germVertex[raw.2]?
  pure (left, right)

def PairingData.levelEdges (d : PairingData) : Array (Nat × Nat) :=
  ((d.stripGermEdges ++ d.equalityRows.toList.map (fun row => (row.firstGerm, row.lastGerm))).filterMap
    d.decodeGermEdge).toArray

def pairingPlan (d : PairingData) : PairingPlan :=
  ⟨d.nodes, d.levelEdges,
    (d.sectorSeeds.map (fun seed => ⟨seed.toSectorSeed.pieces d.overlapGraph, seed.sign⟩)).toArray⟩

def PairingCheck.eventOrder (values : BoundaryValueData) (d : PairingData) : Bool :=
  let events := d.projectionEvents.toList
  let adjacent := events.zip (events.drop 1)
  decide (events.Nodup ∧ d.eventComparisons.size = adjacent.length) &&
    (adjacent.zip d.eventComparisons.toList).all (fun ((left, right), receipt) =>
      decide (LocalOrderCheck.comparisonWithZero values right left receipt = some .lt))

def PairingCheck.trace (values : BoundaryValueData) (d : PairingData) (row : TraceStepRow) : Bool :=
  row.criticalEvents.toList.all (fun event => d.projectionEvents.toList.contains event) &&
  row.scalarComparisons.toList.all (fun comparison => decide (comparison < values.comparisons.size)) &&
  (match row.identity with
    | none => true
    | some identity => d.algebraicReceipts.toList.contains identity)

def PairingCheck.node (orders : LocalOrderData) : PairingNode → Bool
  | .levelVertex mark order => orders.interior.toList.any
      (fun row => decide (row.mark = mark ∧ row.differentialOrder = order))
  | _ => true

def PairingCheck.transports (d : PairingData) : Bool :=
  d.seamTransports.toList.all (fun row =>
    match d.seamRows[row]? with
    | none => false
    | some (a, b) =>
      match d.germVertex[a]?, d.germVertex[b]? with
      | some x, some y => decide (x = y)
      | _, _ => false) &&
  d.outsidePieceTransports.toList.all (fun row =>
    match d.pieceOverlapRows[row]? with
    | some (a, b) => decide (a < d.pieceCount ∧ b < d.pieceCount ∧ a ≠ b)
    | none => false)

def PairingData.checkStrip (d : PairingData) (values : BoundaryValueData) (row : PairingStripRow) : Bool :=
  checkOrderedStrip row.strip values &&
  (match d.orderedSections[row.leftSection]?, d.orderedSections[row.rightSection]? with
    | some left, some right => decide (left.toList = row.strip.leftGerms ∧ right.toList = row.strip.rightGerms)
    | _, _ => false) &&
  (row.strip.leftGerms ++ row.strip.rightGerms).all (fun i => decide (i < d.germVertex.size))

def PairingCheck.equality (d : PairingData) (row : PairingEqualityRow) : Bool :=
  decide (row.firstGerm < d.germVertex.size ∧ row.lastGerm < d.germVertex.size) &&
  match d.traces[row.trace]? with
  | none => false
  | some trace => decide (trace.stage = .level ∧ trace.edge = row.owner) && trace.identity.isSome

/-- The executable checks for the indexed pairing plan, independently of the
analytic interpretation of the algebraic and geometric receipts. -/
def checkPairing (orders : LocalOrderData) (values : BoundaryValueData) (d : PairingData) : Bool :=
  (PairingCheck.eventOrder values d &&
    d.traces.toList.all (PairingCheck.trace values d) &&
    d.nodes.toList.all (PairingCheck.node orders) &&
    d.germVertex.toList.all (fun j => decide (j < d.nodes.size)) &&
    d.equalityRows.toList.all (PairingCheck.equality d) &&
    PairingCheck.transports d) &&
  (d.strips.toList.all (d.checkStrip values)) &&
  (checkSectorSeeds d.overlapGraph values orders.zero (d.sectorSeeds.map PairingSectorSeed.toSectorSeed) &&
    d.sectorSeeds.all (fun seed => decide (seed.toSectorSeed.readSign values orders.zero = some seed.sign)))

theorem checkPairing_strip_checked {orders : LocalOrderData} {values : BoundaryValueData} {d : PairingData}
    (accepted : checkPairing orders values d = true) {row : PairingStripRow} (inData : row ∈ d.strips.toList) :
    checkOrderedStrip row.strip values = true := by
  simp only [checkPairing, Bool.and_eq_true] at accepted
  have check := List.all_eq_true.mp accepted.1.2 row inData
  simp only [PairingData.checkStrip, Bool.and_eq_true] at check
  exact check.1.1

theorem checkPairing_sector_covered {orders : LocalOrderData} {values : BoundaryValueData} {d : PairingData}
    (accepted : checkPairing orders values d = true) (i : Fin d.pieceCount) :
    ∃ seed ∈ d.sectorSeeds, d.overlapGraph.Reachable i seed.piece ∧
      seed.toSectorSeed.readSign values orders.zero = some seed.sign := by
  simp only [checkPairing, Bool.and_eq_true] at accepted
  obtain ⟨raw, inRaw, reachable, _⟩ := checkSectorSeeds_coverage _ _ _ _ accepted.2.1 i
  obtain ⟨seed, inSeeds, rfl⟩ := List.mem_map.mp inRaw
  exact ⟨seed, inSeeds, reachable, of_decide_eq_true (List.all_eq_true.mp accepted.2.2 seed inSeeds)⟩

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.checkPairing_sector_covered
