module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The lower and upper label bounds in one distinct-cut window. -/
structure LownerLabelBounds where
  lower : ℕ
  upper : ℕ

def lownerWindowLabelBound (window : LownerFormulaWindow) (label : ℕ) (floor : ℤ) : ℕ :=
  (floor + if window.cutBelow label then 0 else 1).toNat

def lownerWindowLabelBounds (window : LownerFormulaWindow)
    (lowerLabel upperLabel : ℕ) (lowerFloor upperFloor : ℤ) : LownerLabelBounds :=
  ⟨lownerWindowLabelBound window lowerLabel lowerFloor,
    lownerWindowLabelBound window upperLabel upperFloor⟩

/-- The specified parity's count in the consecutive tail, including the lower endpoint. -/
def LownerLabelBounds.tailCount (b : LownerLabelBounds) (parity : ℕ) : ℕ :=
  (b.upper - b.lower + if b.lower % 2 = parity % 2 then 1 else 0) / 2

def LownerLabelBounds.count (b : LownerLabelBounds) (parity : ℕ) : ℕ :=
  b.lower + b.tailCount parity

@[irreducible]
def LownerLabelBounds.labels (b : LownerLabelBounds) (parity : ℕ) : List ℕ :=
  let first := b.lower + if b.lower % 2 = parity % 2 then 0 else 1
  List.range b.lower ++ (List.range (b.tailCount parity)).map (fun j => first + 2 * j)

structure LownerDigit where
  value : ℚ
  derivative : ℚ

def LownerDigit.zero : LownerDigit := ⟨0, 0⟩

def LownerDigit.add (a b : LownerDigit) : LownerDigit :=
  ⟨a.value + b.value, a.derivative + b.derivative⟩

/-- One active term and the label at its head. Terms of several orders can share a label. -/
structure LownerHurwitzTerm where
  label : ℕ
  phase : ℚ
  order : ℕ
  coefficient : ℚ

def LownerHurwitzTerm.digit (t : LownerHurwitzTerm) (k : ℕ) : LownerDigit :=
  let arg := t.phase + k
  let value := t.coefficient / arg ^ t.order
  ⟨value, -(t.order : ℚ) * value / arg⟩

/-- Partial sums including the empty sum, reused at every index of the unit class. -/
@[irreducible]
def LownerHurwitzTerm.prefix (t : LownerHurwitzTerm) (n : ℕ) : Array LownerDigit :=
  (List.range n).foldl (fun ds k =>
    ds.push ((ds.back?.getD LownerDigit.zero).add (t.digit k)))
    #[LownerDigit.zero]

/-- An ordinary phase at one is the right endpoint even when a fractional
    source for the same phase would be represented at zero. -/
def lownerOrdinaryDigitCount (window : LownerFormulaWindow) (term : LownerHurwitzTerm)
    (j : ℕ) : ℕ :=
  j + if decide (term.phase < 1) && window.cutBelow term.label then 1 else 0

def lownerArmDigitCount (window : LownerFormulaWindow) (head j n : ℕ) (floor : ℤ) : ℕ :=
  min n (((j : ℤ) - floor + if window.cutBelow head then 1 else 0).toNat)

def lownerArmBeforePole (window : LownerFormulaWindow) (head j : ℕ) (floor : ℤ) : Bool :=
  decide ((j : ℤ) < floor) ||
    (decide ((j : ℤ) = floor) && !window.cutBelow head)

/-- Sum the selected term prefixes at a single actual label. -/
def lownerReadDigit (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (count : LownerHurwitzTerm → ℕ) : LownerDigit :=
  sources.foldl (fun d (t, digits) =>
    d.add (digits[count t]?.getD LownerDigit.zero)) LownerDigit.zero

def lownerBlockEntry (digits : ℕ → LownerDigit) (i j : ℕ) : ℚ :=
  if i = j then (digits i).derivative
  else ((digits j).value - (digits i).value) / ((j : ℚ) - i)

end CatalanCore.Uniform.Content.Generic.UR
