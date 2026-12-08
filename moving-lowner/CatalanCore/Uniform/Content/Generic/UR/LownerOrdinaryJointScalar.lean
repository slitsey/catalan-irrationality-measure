module

public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
public import CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryAbsorption
public import CatalanCore.Uniform.Content.Generic.UR.RootOperator

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- A pivot in the shared joint recurrence: previous divisor, pivot, and its two
    mass/digit loads. Recording it does not perform a second elimination. -/
structure LownerOrdinaryJointPivot (α : Type) where
  previous : α
  pivot : α
  columnLoad : α × α
  rowLoad : α × α

structure LownerOrdinaryJointTrace (α β : Type) where
  moments : List β × List β
  pivots : List (LownerOrdinaryJointPivot α)

/-- The existing structural joint recurrence with a writer for pivot loads.
    It calls the producer's pivot choice and frame update without changing them. -/
private def lownerOrdinaryJointTrace {α β : Type} [Zero α] [DecidableEq α]
    (step : α → α → α → α → α → Option α)
    (emit : α → (α × α) → β) :
    ℕ → α → LownerJointFrame α → Option (LownerOrdinaryJointTrace α β)
  | 0, q, A =>
    if A.columns.isEmpty then some ⟨([], A.rows.map (fun r => emit q r.load)), []⟩
    else none
  | n + 1, q, A =>
    match A.columns with
    | [] => some ⟨([], A.rows.map (fun r => emit q r.load)), []⟩
    | c :: cs =>
      match choosePivot A.rows with
      | none =>
        (lownerOrdinaryJointTrace step emit n q ⟨cs, dropFirstColumn A.rows⟩).map fun next =>
          { next with moments := (emit q c :: next.moments.1, next.moments.2) }
      | some (pivot, rest) =>
        let p := pivot.entries.headD 0
        (updateFrame (step q p) c cs pivot rest).bind fun nextFrame =>
          (lownerOrdinaryJointTrace step emit n p nextFrame).map fun next =>
            { next with pivots := ⟨q, p, c, pivot.load⟩ :: next.pivots }

/-- Erasing the pivot writer gives exactly the producer recurrence, including
    every failure branch. No rank or solve hypothesis is required. -/
private theorem lownerOrdinaryJointTrace_moments {α β : Type} [Zero α] [DecidableEq α]
    (step : α → α → α → α → α → Option α)
    (emit : α → (α × α) → β) (fuel : ℕ) (q : α) (A : LownerJointFrame α) :
    (lownerOrdinaryJointTrace step emit fuel q A).map LownerOrdinaryJointTrace.moments =
      readJoint step emit fuel q A := by
  induction fuel generalizing q A with
  | zero =>
    simp only [lownerOrdinaryJointTrace, readJoint]
    split <;> rfl
  | succ n ih =>
    cases hcs : A.columns with
    | nil => simp only [lownerOrdinaryJointTrace, readJoint, hcs, Option.map_some]
    | cons c cs =>
      cases hp : choosePivot A.rows with
      | none =>
        simp only [lownerOrdinaryJointTrace, readJoint, hcs, hp]
        rw [← ih q (⟨cs, dropFirstColumn A.rows⟩ : LownerJointFrame α)]
        cases lownerOrdinaryJointTrace step emit n q
          (⟨cs, dropFirstColumn A.rows⟩ : LownerJointFrame α) <;> rfl
      | some pair =>
        obtain ⟨pivot, rest⟩ := pair
        simp only [lownerOrdinaryJointTrace, readJoint, hcs, hp]
        cases hu : updateFrame (step q (pivot.entries.headD 0)) c cs pivot rest with
        | none => rfl
        | some nextFrame =>
          simp only [Option.bind_some]
          rw [← ih (pivot.entries.headD 0) nextFrame]
          cases lownerOrdinaryJointTrace step emit n (pivot.entries.headD 0) nextFrame <;> rfl

/-- An unnormalised quadratic; all hot-loop arithmetic remains integral. -/
structure LownerOrdinaryScalarTriple where
  constant : RootFraction
  linear : RootFraction
  quadratic : RootFraction

private def ordinaryScalarZero : LownerOrdinaryScalarTriple :=
  ⟨⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩

private def ordinaryScalarAdd (a b : LownerOrdinaryScalarTriple) :
    LownerOrdinaryScalarTriple :=
  ⟨a.constant.add b.constant, a.linear.add b.linear, a.quadratic.add b.quadratic⟩

/-- Decoding one Bareiss pivot uses scale D*q for every load and the pivot.
    Thus the pairing denominator is D*q*p, not (D*q)^2*p. -/
def LownerOrdinaryJointPivot.integerTriple (D : ℤ) (p : LownerOrdinaryJointPivot ℤ) :
    LownerOrdinaryScalarTriple :=
  let den := D * p.previous * p.pivot
  let w := p.columnLoad
  let v := p.rowLoad
  ⟨⟨w.2 * v.2, den⟩, ⟨-(w.1 * v.2 + w.2 * v.1), den⟩,
    ⟨w.1 * v.1, den⟩⟩

def LownerOrdinaryScalarTriple.eval (s : LownerOrdinaryScalarTriple) (z : ℚ) : ℚ :=
  s.constant.toRat + s.linear.toRat * z + s.quadratic.toRat * z ^ 2

/-- The exact reference contribution is the shifted Schur-pivot pairing. -/
def LownerOrdinaryJointPivot.rationalPairing (p : LownerOrdinaryJointPivot ℚ) (z : ℚ) : ℚ :=
  (p.columnLoad.2 - z * p.columnLoad.1) *
    (p.rowLoad.2 - z * p.rowLoad.1) / p.pivot

/-- This is the already-written shifted-pivot law, instantiated with both loads. -/
theorem lownerOrdinaryJointPivot_pairing (p : LownerOrdinaryJointPivot ℚ) (z : ℚ) :
    p.rationalPairing z = p.columnLoad.2 * p.rowLoad.2 / p.pivot -
      z * (p.columnLoad.1 * p.rowLoad.2 / p.pivot +
        p.columnLoad.2 * p.rowLoad.1 / p.pivot) +
      z ^ 2 * (p.columnLoad.1 * p.rowLoad.1 / p.pivot) :=
  lownerOrdinary_shifted_pivot p.pivot p.columnLoad.1 p.columnLoad.2
    p.rowLoad.1 p.rowLoad.2 z

#print axioms lownerOrdinaryJointTrace_moments
#print axioms lownerOrdinaryJointPivot_pairing

/-- The polynomial is formed with integer fractions; rational normalisation is
    delayed until a candidate level is actually evaluated. -/
structure LownerOrdinaryJointScalarRead where
  moments : List (ℚ × ℚ) × List (ℚ × ℚ)
  scalar : LownerOrdinaryScalarTriple

@[irreducible]
private def lownerOrdinaryJointIntegerScalar (A : LownerJointFrame ℚ) :
    Option LownerOrdinaryJointScalarRead :=
  CatalanCore.Linalg.PackedMatrix.forceNat (commonDenominator (inputValues A)) fun d =>
    let frame := A.mapValues (encode (d : ℤ))
    (lownerOrdinaryJointTrace integerStep (fun q p => pairMap (decode (d : ℤ) q) p)
      A.columns.length 1 frame).map fun trace =>
        ⟨trace.moments, trace.pivots.foldl
          (fun acc p => ordinaryScalarAdd acc (p.integerTriple (d : ℤ))) ordinaryScalarZero⟩

 private theorem lownerOrdinaryJointIntegerScalar_moments (A : LownerJointFrame ℚ) :
    (lownerOrdinaryJointIntegerScalar A).map LownerOrdinaryJointScalarRead.moments =
      integerMoments A := by
  unfold lownerOrdinaryJointIntegerScalar integerMoments
  simp only [CatalanCore.Linalg.PackedMatrix.forceNat_eq, Option.map_map, Function.comp_def]
  exact lownerOrdinaryJointTrace_moments _ _ _ _ _

private def ordinaryRationalTriple (p : LownerOrdinaryJointPivot ℚ) :
    LownerOrdinaryScalarTriple :=
  let w := p.columnLoad
  let v := p.rowLoad
  ⟨RootFraction.ofRat (w.2 * v.2 / p.pivot),
    RootFraction.ofRat (-(w.1 * v.2 + w.2 * v.1) / p.pivot),
    RootFraction.ofRat (w.1 * v.1 / p.pivot)⟩

/-- Rational fallback uses exactly the same pivot writer and ordering. -/
private def lownerOrdinaryJointScalarReference (A : LownerJointFrame ℚ) :
    LownerOrdinaryJointScalarRead :=
  let trace := (lownerOrdinaryJointTrace rationalStep (fun _ p => p)
    A.columns.length 1 A).getD ⟨([], []), []⟩
  ⟨trace.moments, trace.pivots.foldl
    (fun acc p => ordinaryScalarAdd acc (ordinaryRationalTriple p)) ordinaryScalarZero⟩

 private theorem lownerOrdinaryJointScalarReference_moments (A : LownerJointFrame ℚ) :
    (lownerOrdinaryJointScalarReference A).moments =
      (lownerJointMomentsReference A).getD ([], []) := by
  have h := lownerOrdinaryJointTrace_moments rationalStep (fun _ p => p)
    A.columns.length 1 A
  unfold lownerOrdinaryJointScalarReference lownerJointMomentsReference
  rw [← h]
  cases lownerOrdinaryJointTrace rationalStep (fun _ p => p) A.columns.length 1 A <;> rfl

/-- Public scalar-carrying read: one fraction-free pass, with the producer's exact
    rational fallback. No separately computed kernel or scalar solve is used. -/
@[irreducible]
def lownerOrdinaryJointScalar (A : LownerJointFrame ℚ) : LownerOrdinaryJointScalarRead :=
  match lownerOrdinaryJointIntegerScalar A with
  | some value => value
  | none => lownerOrdinaryJointScalarReference A

 theorem lownerOrdinaryJointScalar_moments (A : LownerJointFrame ℚ) :
    (lownerOrdinaryJointScalar A).moments = lownerJointMoments A := by
  have h := lownerOrdinaryJointIntegerScalar_moments A
  unfold lownerOrdinaryJointScalar lownerJointMoments
  cases ht : lownerOrdinaryJointIntegerScalar A with
  | none =>
    simp only [ht, Option.map_none] at h
    rw [← h]
    exact lownerOrdinaryJointScalarReference_moments A
  | some value =>
    simp only [ht, Option.map_some] at h
    rw [← h]

#print axioms lownerOrdinaryJointIntegerScalar_moments
#print axioms lownerOrdinaryJointScalarReference_moments
#print axioms lownerOrdinaryJointScalar_moments
end CatalanCore.Uniform.Content.Generic.UR





