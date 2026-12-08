module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmHigher

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- Integer numerators of one affine function, at a common positive
denominator fixed by the geometry chamber. -/
structure LownerArmClosedLine where
  constant : ℤ
  slope : ℤ
  deriving DecidableEq

def LownerArmClosedLine.zero : LownerArmClosedLine := ⟨0, 0⟩

def LownerArmClosedLine.add (f g : LownerArmClosedLine) : LownerArmClosedLine :=
  ⟨f.constant + g.constant, f.slope + g.slope⟩

def LownerArmClosedLine.scale (n : ℤ) (f : LownerArmClosedLine) : LownerArmClosedLine :=
  ⟨n * f.constant, n * f.slope⟩

def LownerArmClosedLine.toForm (q : ℕ) (f : LownerArmClosedLine) : Form :=
  ⟨(f.constant : ℚ) / q, (f.slope : ℚ) / q⟩

/-- The two row-period lists after columns are identified with the
opposite parity. Their common mass is half the residue interval. -/
structure LownerArmClosedUnitCell where
  mass : LownerArmClosedLine
  left : List ℕ
  right : List ℕ

def LownerArmClosedUnitCell.size (c : LownerArmClosedUnitCell) : ℕ :=
  c.left.length + c.right.length

def LownerArmClosedUnitCell.cover (c : LownerArmClosedUnitCell) (omittedPeriod : ℕ) : ℕ :=
  min (min c.left.length c.right.length)
    (c.left.countP (· != omittedPeriod) + c.right.countP (· != omittedPeriod))

/-- Presence, the central edge, and the number of nonempty stars for
one exceptional period, read from the two actual label lists. -/
structure LownerArmClosedPeriodStats where
  present : ℕ
  central : Bool
  stars : ℕ

def LownerArmClosedUnitCell.periodStats (c : LownerArmClosedUnitCell)
    (omittedPeriod t : ℕ) : LownerArmClosedPeriodStats :=
  let left := c.left.contains t
  let right := c.right.contains t
  let a := left.toNat
  let b := right.toNat
  ⟨a + b, left && right && (t != omittedPeriod),
    (left && decide (b < c.right.length)).toNat +
      (right && decide (a < c.left.length)).toNat⟩

/-- Sum integer mass numerators with the integer coefficient of an
explicit cover line. -/
def lownerArmClosedMassSum {α : Type} (cells : List α) (mass : α → LownerArmClosedLine)
    (count : α → ℤ) : LownerArmClosedLine :=
  cells.foldl (fun line c => line.add ((mass c).scale (count c))) LownerArmClosedLine.zero

def LownerArmClosedPeriodStats.unitExtra (s : LownerArmClosedPeriodStats) : ℤ :=
  if s.central then 1 else s.stars

/-- The closed unit-only assignment. One baseline line followed by
the two extremal depths for each physical period. The caller fixes the
half-mass denominator once for this geometry chamber. -/
def lownerArmClosedUnitLines (order periods : ℕ) (cells : List LownerArmClosedUnitCell) :
    List LownerArmClosedLine :=
  let base := lownerArmClosedMassSum cells LownerArmClosedUnitCell.mass (fun c => c.size)
  let head := base.scale order
  let cover := lownerArmClosedMassSum cells LownerArmClosedUnitCell.mass (fun c => c.cover 0)
  head.add (cover.scale 2) ::
    (List.range periods).flatMap fun t =>
      let stats := cells.map fun c => (c.mass, c.periodStats 0 t)
      let present := lownerArmClosedMassSum stats Prod.fst (fun c => c.2.present)
      let central := lownerArmClosedMassSum stats Prod.fst (fun c => c.2.central.toNat)
      let extra := lownerArmClosedMassSum stats Prod.fst (fun c => c.2.unitExtra)
      let intercept := head.add (extra.scale 2)
      let increment := (base.add (present.scale (-2))).add (central.scale 2)
      [intercept.add increment, intercept.add (increment.scale order)]

/-- Rational affine candidate list in the native common-rank coordinate. -/
def lownerArmClosedUnitForms (q order periods : ℕ) (cells : List LownerArmClosedUnitCell) :
    List Form := (lownerArmClosedUnitLines order periods cells).map (LownerArmClosedLine.toForm q)

theorem lownerArmClosedUnitLines_length (order periods : ℕ)
    (cells : List LownerArmClosedUnitCell) :
    (lownerArmClosedUnitLines order periods cells).length = 1 + 2 * periods := by
  simp [lownerArmClosedUnitLines, List.length_flatMap, Nat.mul_comm, Nat.add_comm]

theorem LownerArmClosedLine.toForm_eval (q : ℕ) (f : LownerArmClosedLine) (x : ℚ) :
    (f.toForm q).eval x = ((f.constant : ℚ) + (f.slope : ℚ) * x) / q := by
  unfold toForm Form.eval
  simp only [div_eq_mul_inv]
  ring

#print axioms lownerArmClosedUnitLines_length
#print axioms LownerArmClosedLine.toForm_eval

end CatalanCore.Uniform.Content.Generic.UR
