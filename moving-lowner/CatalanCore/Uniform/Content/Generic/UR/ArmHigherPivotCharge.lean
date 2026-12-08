module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherCandidates
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL
open scoped Matrix

/-- A physical residual or an opposite missing-pivot label, with its
period, cell and relative residue parity. -/
structure ArmHigherResidualType where
  cell : ArmHigherResidueCell
  parity : Bool
  period : ℕ
  border : Bool
  deriving DecidableEq

/-- Enumerate actual residual roles, ordered by cell, parity and period. -/
def armHigherPivotTypes (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) :
    List ArmHigherResidualType × List ArmHigherResidualType :=
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let stop := g + 1 + 2 * s
  let number := max (⌊stop / x⌋₊ + 1) (Q.principalPeriods + Q.alternatingPeriods)
  let cells := armHigherResidueCells D M u x
  let side (isRow : Bool) : List ArmHigherResidualType :=
    cells.flatMap fun I => [false, true].flatMap fun b =>
      let (pr, pc) := armHigherPivotPeriods Q b
      let own := if isRow then pr else pc
      let opposite := if isRow then pc else pr
      (List.range number).flatMap fun (j : ℕ) =>
        let w := (j : ℚ) * x + armHigherCellMid I
        let common := decide (g ≤ w ∧ w < g + 1)
        let suffix := decide (g + 1 ≤ w ∧ w < stop)
        let parity := armHigherRowParity j b
        let here := common || (suffix && parity == isRow)
        let there := common || (suffix && parity != isRow)
        (if here && !(own.contains j) then [⟨I, b, j, false⟩] else []) ++
          (if opposite.contains j && !there then [⟨I, b, j, true⟩] else [])
  (side true, side false)

/-- Half an interval width is the mass of one parity of one period. -/
def armHigherTypeMass (T : ArmHigherResidualType) : ℚ :=
  (T.cell.hi - T.cell.lo) / 2

/-- A common denominator and the polynomial numerators of both projected
two-component vectors. -/
structure ArmHigherProjectedDigits where
  den : Polynomial ℚ
  leading : Polynomial ℚ × Polynomial ℚ
  first : Polynomial ℚ × Polynomial ℚ

private noncomputable def armHigherBorderDigit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (T : ArmHigherResidualType)
    (period : ℕ) (first : Bool) : Polynomial ℚ :=
  if T.border then
    if !first && T.period == period then 1 else 0
  else armHigherPivotEntry D M u x Q T.cell first T.period period

/-- Project both digits with the adjugate of the same-residue leading block.
An omitted label has zero initial load and its unit-border attachment. -/
noncomputable def armHigherProjectDigits (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (isRow : Bool)
    (T : ArmHigherResidualType) : ArmHigherProjectedDigits :=
  let B := armHigherLocalPivot D M u x Q T.cell T.parity
  let rows := if isRow then B.rows else B.cols
  let cols := if isRow then B.cols else B.rows
  let B₀ := if isRow then B.leading else B.leading.transpose
  let B₁ := if isRow then B.first else B.first.transpose
  let d := B₀.det
  let J := B₀.adjugate
  let s (j : ℕ) (first : Bool) :=
    Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid T.cell) j first false)
  let border (first : Bool) (i : Fin B.rows.length) :=
    armHigherBorderDigit D M u x Q T (cols.getD i.val 0) first
  let component (second : Bool) :=
    let γ₀ j := if second then s j false else 1
    let γ₁ j := if second then s j true else 0
    let U₀ := J *ᵥ fun i => γ₀ (rows.getD i.val 0)
    let cost := B₁ *ᵥ U₀
    let U₁ := J *ᵥ fun i => d * γ₁ (rows.getD i.val 0) - cost i
    let initial₀ := if T.border then 0 else γ₀ T.period
    let initial₁ := if T.border then 0 else γ₁ T.period
    (initial₀ * d ^ 2 - (border false ⬝ᵥ U₀) * d,
      initial₁ * d ^ 2 - (border false ⬝ᵥ U₁) - (border true ⬝ᵥ U₀) * d)
  let left := component false
  let right := component true
  ⟨d ^ 2, (left.1, right.1), (left.2, right.2)⟩

/-- The leading Schur numerator over the leading determinant for a
common-residue row/column pair. -/
noncomputable def armHigherLeadingSchur (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (R C : ArmHigherResidualType) : Polynomial ℚ :=
  let B := armHigherLocalPivot D M u x Q R.cell R.parity
  let left (i : Fin B.rows.length) := armHigherBorderDigit D M u x Q R (B.cols.getD i.val 0) false
  let right (i : Fin B.rows.length) := armHigherBorderDigit D M u x Q C (B.rows.get i) false
  let corner :=
    match R.border, C.border with
    | false, false => armHigherPivotEntry D M u x Q R.cell false R.period C.period
    | true, true => 0
    | _, _ => if R.period = C.period then 1 else 0
  B.leading.det * corner - left ⬝ᵥ (B.leading.adjugate *ᵥ right)

/-- Certified entry charge. Two wedge coefficients control distinct residues;
the same-residue comparison also accounts for the divisor and the Schur digit. -/
noncomputable def armHigherPivotWeight (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (R C : ArmHigherResidualType) : ℕ := by
  classical
  let vr := armHigherProjectDigits D M u x Q true R
  let vc := armHigherProjectDigits D M u x Q false C
  let wedge (a b : Polynomial ℚ × Polynomial ℚ) := a.1 * b.2 - a.2 * b.1
  let far :=
    if wedge vr.leading vc.leading ≠ 0 then 1
    else if wedge vr.leading vc.first + wedge vr.first vc.leading ≠ 0 then 2
    else 3
  let score :=
    if R.cell = C.cell ∧ R.parity = C.parity then
      let near := if R.period = C.period then 0 else far - 1
      let schur := if armHigherLeadingSchur D M u x Q R C = 0 then 1 else 0
      min far (max near schur)
    else far
  exact armHigherOrder D + 1 - score

/-- The universally quantified row and column variables satisfy every
actual type constraint and lie between zero and h. -/
def armHigherFeasible (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (ur uc : List ℕ) : Prop :=
  let (rows, cols) := armHigherPivotTypes D M u x Q
  ur.length = rows.length ∧ uc.length = cols.length ∧
    (∀ v ∈ ur, v ≤ armHigherOrder D + 1) ∧ (∀ v ∈ uc, v ≤ armHigherOrder D + 1) ∧
    ∀ (i : Fin rows.length) (j : Fin cols.length),
      armHigherPivotWeight D M u x Q (rows.get i) (cols.get j) ≤
        ur.getD i.val 0 + uc.getD j.val 0

/-- Positive part of the normalized pivot debit plus the weighted variables. -/
def armHigherPivotCharge (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (ur uc : List ℕ) : ℚ :=
  let (rows, cols) := armHigherPivotTypes D M u x Q
  let residual := (rows.map armHigherTypeMass).sum
  let cost (ts : List ArmHigherResidualType) (vs : List ℕ) :=
    (ts.zipWith (fun t v => armHigherTypeMass t * (v : ℚ)) vs).sum
  max 0 (((armHigherOrder D : ℚ) + 1) * (1 + armModeRankSuffix M - residual) +
    cost rows ur + cost cols uc)

#print axioms armHigherPivotAdmitted
#print axioms armHigherFeasible
#print axioms armHigherPivotCharge

end CatalanCore.Uniform.Content.Generic.UR
