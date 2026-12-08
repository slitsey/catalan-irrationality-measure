module

public import CatalanCore.Uniform.Decay.Class.CurveSignChecks
public import CatalanCore.Uniform.Decay.Class.CurveSignClosedFormIdentity
public import CatalanCore.Uniform.Decay.Class.CurveSignDiscCharacteristicCheck
public import CatalanCore.Uniform.Decay.Class.CurveSignKrawczykData

@[expose] public section
namespace CatalanCore.Uniform.Decay.Class.CurveSign

open CatalanCore.Uniform.Decay.CurveSign

abbrev ClosedFormScalarExpr (n : ℕ) := SturmScalarExpr n

structure ClosedFormComplexExpr (n : ℕ) where
  realPart : ClosedFormScalarExpr n
  imagPart : ClosedFormScalarExpr n

structure ClosedFormComplexPolynomial (n : ℕ) where
  realCoefficients : SturmPolynomialExpr n
  imagCoefficients : SturmPolynomialExpr n

/-- The auxiliary coordinates are recorded after the exact real parameters.
Complex coordinates in a real algebraic relation occupy adjacent entries. -/
abbrev ClosedFormRelation (n arity : ℕ) := List (CandidatePolynomial (Fin n ⊕ Fin arity))

structure ClosedFormDiscReceipt (n : ℕ) where
  names : ℕ
  values : Fin names → ClosedFormComplexExpr n
  factors : DiscCharacteristicData names

inductive ClosedFormPhaseExpr (n : ℕ) where
  | characteristic (numerator denominatorSquare : ClosedFormComplexPolynomial n)
      (disc : Option (ClosedFormDiscReceipt n))
  | algebraic (phaseRelation : ClosedFormRelation n 4)
  | integral (derivativeRelation : ClosedFormRelation n 4)

inductive ClosedFormEndpoint (n : ℕ) where
  | negativeInfinity
  | finite (value : ClosedFormScalarExpr n)
  | positiveInfinity

inductive ClosedFormCoordinate (n : ℕ) where
  | identity
  | rational (numerator denominator : ClosedFormComplexPolynomial n)
  | algebraic (relation : ClosedFormRelation n 4) (branch : Nat)

inductive ClosedFormRegion (n : ℕ) where
  | all
  | test (expression : CandidatePolynomial (Fin n ⊕ Fin 2)) (order : Ordering)
  | intersection (left right : ClosedFormRegion n)
  | union (left right : ClosedFormRegion n)
  | complement (region : ClosedFormRegion n)

/-- A marked chart gives algebraic coordinates and boundary equations. The
producer computes chart sections and transports the actual analytic lifts. -/
structure ClosedFormChart (n : ℕ) where
  bank : Nat
  /-- Maps a local chart coordinate to the base coordinate. -/
  projection : ClosedFormCoordinate n
  region : ClosedFormRegion n
  frontier : Array (ClosedFormRelation n 2)

structure ClosedFormSeam (n : ℕ) where
  firstChart : Nat
  firstSide : Nat
  secondChart : Nat
  secondSide : Nat
  transport : ClosedFormCoordinate n
  reversed : Bool

inductive ClosedFormRayOrientation
  | outward
  | inward

inductive ClosedFormLeg (n : ℕ) where
  /-- Both endpoints are local coordinates in this chart. -/
  | chord (chart : Nat) (first last : ClosedFormComplexExpr n)
  /-- The start and direction are local to this chart. -/
  | ray (chart : Nat) (start direction : ClosedFormComplexExpr n) (orientation : ClosedFormRayOrientation)
  /-- Endpoints use the real base coordinate on the named bank. -/
  | bank (bank : Nat) (first last : ClosedFormEndpoint n)
  /-- The coordinate map takes the real parameter to a local chart point. -/
  | parametrized (chart : Nat) (coordinate : ClosedFormCoordinate n) (first last : ClosedFormEndpoint n)

inductive ClosedFormDifferential
  | phase
  | phaseDerivative
  | phaseDerivativeMoment (power : Nat)
  | logarithmicPhaseDerivative

structure ClosedFormPeriod (n : ℕ) where
  differential : ClosedFormDifferential
  legs : List (ClosedFormLeg n)

inductive ClosedFormComponent
  | real
  | imaginary

structure ClosedFormPeriodTerm where
  period : Nat
  component : ClosedFormComponent
  coefficient : ℚ

structure ClosedFormResidual (n : ℕ) where
  terms : List ClosedFormPeriodTerm
  offset : ClosedFormScalarExpr n
  piOffset : ℚ

/-- A zero-dimensional normalization is allowed for a fixed characteristic. -/
structure ClosedFormNormalizationReceipt (n : ℕ) where
  dimension : ℕ
  parameters : Fin dimension → Fin n
  intervals : Fin n → RatInterval
  periods : Array (ClosedFormPeriod n)
  residuals : Fin dimension → ClosedFormResidual n
  krawczyk : KrawczykCert dimension
  equations : List (SturmPolynomialExpr n)
  roots : Array (RootCheckRow n)

structure ClosedFormPole (n : ℕ) where
  /-- Point in the local coordinate of `chart`. -/
  point : ClosedFormComplexExpr n
  chart : Nat
  order : ℕ
  residue : ClosedFormComplexExpr n
  charge : Option ℚ

structure ClosedFormBranch (n : ℕ) where
  /-- Point in the local coordinate of `chart`, whose projection is the base branch point. -/
  point : ClosedFormComplexExpr n
  chart : Nat
  ramification : ℕ
  /-- Real projection of the local point’s isolation box. -/
  realBox : RatInterval
  /-- Imaginary projection of the local point’s isolation box. -/
  imaginaryBox : RatInterval
  phaseValue : Option Nat

inductive ClosedFormBandKind
  | old
  | probe
  | saturated
  | void
  | exterior

structure ClosedFormBand (n : ℕ) where
  /-- Initial endpoint in the real base coordinate of the marked bank. -/
  first : ClosedFormEndpoint n
  /-- Terminal endpoint in the same real base coordinate. -/
  last : ClosedFormEndpoint n
  kind : ClosedFormBandKind
  capacity : ℚ
  firstPhasePi : Option ℚ
  lastPhasePi : Option ℚ
  level : Option Nat

structure ClosedFormBank (n : ℕ) where
  realPieces : List (ClosedFormBand n)
  seedChart : Nat
  /-- Normalization seed in the local coordinate of `seedChart`. -/
  seedPoint : ClosedFormComplexExpr n
  seedPhase : ClosedFormComplexExpr n
  seedPhasePi : ℚ
  selectedLevel : Option Nat
  fieldScale : ℚ
  fieldHeightPi : ℚ

structure ClosedFormPhysicalRay (n : ℕ) where
  bank : Nat
  startChart : Nat
  /-- Junction in the local coordinate of `startChart`. -/
  junction : ClosedFormComplexExpr n
  rayChart : Nat
  /-- Origin of the affine parameterization in `rayChart`. Its projection gives the physical path. -/
  origin : ClosedFormComplexExpr n
  /-- Direction of the affine parameterization in `rayChart`. -/
  direction : ClosedFormComplexExpr n
  startParameter : ℚ

/-- A simply connected charted carrier is the case genus zero and one
boundary component. Seams here describe the supplied atlas; the producer
selects the proper cuts it needs from the normalized geometry. -/
structure ClosedFormMarking (n : ℕ) where
  genus : ℕ
  boundaryComponents : ℕ
  charts : Array (ClosedFormChart n)
  seams : Array (ClosedFormSeam n)
  physical : Array (ClosedFormPhysicalRay n)

inductive ClosedFormQuantity
  | phase (component : ClosedFormComponent)
  | primitive (component : ClosedFormComponent)
  | verticalDerivative
  | traceSlope
  | dividedSlope

inductive ClosedFormEndpointSide
  | increasing
  | decreasing
  | upper
  | lower

inductive ClosedFormEvaluationTarget (n : ℕ) where
  | algebraic (expression : ClosedFormScalarExpr n)
  /-- The evaluation point is expressed in the local coordinate of `chart`. -/
  | point (chart : Nat) (point : ClosedFormComplexExpr n) (quantity : ClosedFormQuantity)
  | limit (chart : Nat) (endpoint : ClosedFormEndpoint n) (side : ClosedFormEndpointSide)
      (quantity : ClosedFormQuantity)
  | period (index : Nat) (component : ClosedFormComponent)

structure ClosedFormPolynomialIdentity (n : ℕ) where
  left : SturmPolynomialExpr n
  right : SturmPolynomialExpr n
  multipliers : List (SturmPolynomialExpr n)

structure ClosedFormEvaluationReceipts (n : ℕ) where
  targets : Array (ClosedFormEvaluationTarget n)
  scalars : BoundaryValueData
  identities : Array (ClosedFormPolynomialIdentity n)

/-- Closed-form data from a solved curve. This syntax contains no sign
assertions on open regions, level arcs, pairing rows, or contour samples. -/
structure MarkedClosedFormData (n : ℕ) where
  form : ClosedFormPhaseExpr n
  normalization : ClosedFormNormalizationReceipt n
  poles : Array (ClosedFormPole n)
  branches : Array (ClosedFormBranch n)
  banks : Array (ClosedFormBank n)
  marking : ClosedFormMarking n
  evaluation : ClosedFormEvaluationReceipts n

def ClosedFormPhaseExpr.check {n : ℕ} : ClosedFormPhaseExpr n → Bool
  | .characteristic _ _ none => true
  | .characteristic _ _ (some receipt) => checkDiscCharacteristic receipt.factors
  | .algebraic relation | .integral relation => !relation.isEmpty

def ClosedFormLeg.check {n : ℕ} (chartCount bankCount : Nat) : ClosedFormLeg n → Bool
  | .chord chart _ _ | .ray chart _ _ _ | .parametrized chart _ _ _ => decide (chart < chartCount)
  | .bank bankId _ _ => decide (bankId < bankCount)

def ClosedFormNormalizationReceipt.check {n : ℕ} (d : ClosedFormNormalizationReceipt n)
    (chartCount bankCount : Nat) : Bool :=
  krawczykCheck d.krawczyk && decide (Function.Injective d.parameters) &&
  decide (∀ i, (d.intervals i).valid = true) &&
  d.periods.all (fun period => !period.legs.isEmpty && period.legs.all (ClosedFormLeg.check chartCount bankCount)) &&
  decide (∀ i, ((d.residuals i).terms.all fun term => decide (term.period < d.periods.size)) = true) &&
  d.roots.all RootCheckRow.check

def ClosedFormEvaluationTarget.check {n : ℕ} (chartCount periodCount : Nat) :
    ClosedFormEvaluationTarget n → Bool
  | .algebraic _ => true
  | .point chart _ _ | .limit chart _ _ _ => decide (chart < chartCount)
  | .period index _ => decide (index < periodCount)

def ClosedFormEvaluationReceipts.check {n : ℕ} (d : ClosedFormEvaluationReceipts n)
    (chartCount periodCount : Nat) (equations : List (SturmPolynomialExpr n)) : Bool :=
  decide (d.targets.size = d.scalars.bounds.size) && checkBoundaryValues d.scalars &&
  d.targets.all (ClosedFormEvaluationTarget.check chartCount periodCount) &&
  d.identities.all (fun identity =>
    checkClosedFormPolynomialIdentity identity.left identity.right equations identity.multipliers)

def ClosedFormMarking.check {n : ℕ} (d : ClosedFormMarking n) (bankCount : Nat) : Bool :=
  decide (0 < d.boundaryComponents ∧ 0 < d.charts.size ∧ 0 < bankCount) &&
  d.charts.all (fun chart => decide (chart.bank < bankCount)) &&
  d.seams.all (fun seam =>
    match d.charts[seam.firstChart]?, d.charts[seam.secondChart]? with
    | some first, some second =>
      decide (seam.firstSide < first.frontier.size ∧ seam.secondSide < second.frontier.size)
    | _, _ => false) &&
  d.physical.all (fun route =>
    decide (route.bank < bankCount ∧ route.startChart < d.charts.size ∧ route.rayChart < d.charts.size ∧
      0 ≤ route.startParameter))

/-- Executable checks of the finite record's scalar receipts and named
algebraic data. The producer interprets all marks at the exact solution. -/
def checkMarkedClosedForm {n : ℕ} (d : MarkedClosedFormData n) : Bool :=
  d.form.check &&
  d.normalization.check d.marking.charts.size d.banks.size &&
  d.marking.check d.banks.size &&
  d.poles.all (fun pole => decide (pole.chart < d.marking.charts.size ∧ 0 < pole.order)) &&
  d.branches.all (fun branch =>
    decide (branch.chart < d.marking.charts.size ∧ 1 < branch.ramification) &&
      branch.realBox.valid && branch.imaginaryBox.valid &&
      branch.phaseValue.all (fun i => decide (i < d.evaluation.targets.size))) &&
  d.banks.all (fun bank =>
    decide (bank.seedChart < d.marking.charts.size ∧ bank.fieldScale ≠ 0) &&
      bank.selectedLevel.all (fun i => decide (i < d.evaluation.targets.size)) &&
      bank.realPieces.all (fun band =>
        decide (0 ≤ band.capacity) && band.level.all (fun i => decide (i < d.evaluation.targets.size)))) &&
  d.evaluation.check d.marking.charts.size d.normalization.periods.size d.normalization.equations

end CatalanCore.Uniform.Decay.Class.CurveSign

