module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherLaw
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmHigherClosedUnit

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- The pivot shape with no pivot periods: its native types carry no border roles. -/
def armHigherEmptyPivot : ArmHigherPivotShape := ⟨.principal, 0, 0, 0⟩

/-- Unit-only point-form support (no half arm); a function of `D.shifts` only. -/
def armHigherUnitOnly (D : TranslatedArmDesign) : Bool := D.shifts.all (· == 1)

/-- The native period window (moving_price.py:107), equal to the pivots' regular cutoff. -/
def armHigherUnitCutoff (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℚ :=
  max (armHigherCountedLow D M) (max (2 * armModeRankSuffix M) (1 / 12))

def armHigherUnitGuard (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ) : Prop :=
  armHigherStructuredSupport D ∧ armHigherUnitOnly D = true ∧ armHigherModeGuard D M ∧
    0 < x ∧ x ≤ armHigherSupportEnd D M u ∧ armHigherUnitCutoff D M < x

/-- Paper :39-43 cells: rational half-width mass and the two parity row-period lists,
read from the empty-pivot native types. The cell's own `mass` field is unused (zero). -/
def armHigherUnitCells (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ) :
    List (ℚ × LownerArmClosedUnitCell) :=
  let rows := (armHigherPivotTypes D M u x armHigherEmptyPivot).1
  (armHigherResidueCells D M u x).map fun I =>
    ((I.hi - I.lo) / 2,
      ⟨LownerArmClosedLine.zero,
        (rows.filter fun T => T.cell == I && !T.parity).map (·.period),
        (rows.filter fun T => T.cell == I && T.parity).map (·.period)⟩)

def armHigherUnitPaperBase (H : ℕ) (cells : List (ℚ × LownerArmClosedUnitCell)) : ℚ :=
  (H : ℚ) * (cells.map fun c => c.1 * (c.2.size : ℚ)).sum +
    2 * (cells.map fun c => c.1 * (c.2.cover 0 : ℚ)).sum

/-- Paper :60 bracket for period t and depth δ. -/
def armHigherUnitPaperLine (H : ℕ) (cells : List (ℚ × LownerArmClosedUnitCell)) (t δ : ℕ) : ℚ :=
  let sum (f : LownerArmClosedUnitCell → ℚ) := (cells.map fun c => c.1 * f c.2).sum
  (H : ℚ) * sum (fun c => (c.size : ℚ)) + 2 * sum (fun c => ((c.periodStats 0 t).unitExtra : ℚ)) +
    (δ : ℚ) * (sum (fun c => (c.size : ℚ)) - 2 * sum (fun c => ((c.periodStats 0 t).present : ℚ)) +
      2 * sum (fun c => (((c.periodStats 0 t).central.toNat : ℕ) : ℚ)))

/-- L3C-R-UNIT-COVER:56-61: t over the physical period range. -/
def armHigherUnitPaperCharge (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x : ℚ) : ℚ :=
  let H := armHigherOrder D
  let cells := armHigherUnitCells D M u x
  (List.range (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)).foldl
    (fun m t => min m (min (armHigherUnitPaperLine H cells t 1)
      (armHigherUnitPaperLine H cells t H)))
    (armHigherUnitPaperBase H cells)

/-- Theorem B (i) branch for the uneliminated unit assignment, in CL02's exact preamble. -/
def TranslatedUnitAssignmentLaw (D : TranslatedArmDesign) : Prop :=
  ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
    ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := (p : ZMod (armConductor D))
      let x : ℚ := (p : ℚ) / n
      0 < n → L * n < (p : ℝ) ^ 2 → p ≤ n * armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
        armHigherUnitGuard D M u.val x →
        ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
          -(n : ℝ) * (armHigherUnitPaperCharge D M u.val x : ℝ) - (armHigherDebit D M : ℝ) ≤ w

end CatalanCore.Uniform.Content.Generic.UR
