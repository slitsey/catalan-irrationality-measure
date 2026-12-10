module

public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmAffineDesign
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffinePoly
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments

/-!
# Symbolic window frame of an affine class (copy-out)

Pure definitions copied verbatim (apart from `private` removal and the namespace) from
`LownerAffineFormula`, `LownerAffineWindowNative` and `LownerAffineRawWindow`, so that the plane
chain imports none of the old-route content modules.  `PlaneSymbolic/FrameRegression.lean`
proves every copy equal to its original; it is never imported by the plane chain.
-/

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic

open HOL LownerAffinePoly
open CatalanCore.Linalg.PackedMatrix (forceNat)

abbrev TwoCoefficients := ℤ × ℤ

structure AffineDigit where
  value : TwoCoefficients
  derivative : TwoCoefficients

def plusCoeffs (a b : TwoCoefficients) : TwoCoefficients :=
  (a.1 + b.1, a.2 + b.2)

def subCoeffs (a b : TwoCoefficients) : TwoCoefficients :=
  (a.1 - b.1, a.2 - b.2)

def scaleCoeffs (c : ℤ) (a : TwoCoefficients) : TwoCoefficients :=
  (c * a.1, c * a.2)

def AffineDigit.plus (a b : AffineDigit) : AffineDigit :=
  ⟨plusCoeffs a.value b.value, plusCoeffs a.derivative b.derivative⟩

def AffineDigit.zero : AffineDigit := ⟨(0, 0), (0, 0)⟩

def normalAffine (a : TwoCoefficients) : Normal :=
  Normal.ofList [a.1, a.2]

structure AffineTerm where
  label : ℕ
  phase : ℚ
  weight : ℚ × ℚ

/-- The cuts and period count are the existing rank-coordinate simple-arm
geometry. Only the coefficient slot of each source is affine. -/
structure LownerAffineClass where
  geometry : LownerArmClass
  terms : List AffineTerm

def lownerAffineClass (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (u : ℕ) :
    LownerAffineClass :=
  let heads : List LownerArmHead := A.shifts.zipIdx.map fun (s, i) =>
    ⟨i + 2, s, (lownerLambdaPoleIndex s u : ℚ) / s.den, M.moveOf s / (1 - M.suffix)⟩
  let terms := A.collectedTerms.filterMap fun (s, _, c) =>
    (heads.find? fun h : LownerArmHead => h.shift == s).map fun h =>
      ⟨h.label, h.phase, c⟩
  ⟨⟨M.suffix / (1 - M.suffix), heads, []⟩, terms⟩

def affineLcmRange (n : ℕ) : ℕ :=
  (List.range n).foldl (fun d i => d.lcm (i + 1)) 1

def affineWeightDenominator (terms : List AffineTerm) : ℕ :=
  terms.foldl (fun d t => (d.lcm t.weight.1.den).lcm t.weight.2.den) 1

def affineDigitScale (a : LownerAffineClass) : ℕ :=
  let n := a.geometry.periods
  let q := a.geometry.heads.foldl (fun q h => max q h.shift.den) 1
  let b := ⌈a.geometry.upper / a.geometry.lowerEnd⌉₊
  (affineLcmRange (q * n)) ^ 2 * affineLcmRange b

def affineWindowKey (index : LownerFormulaIndex) (heads src : List ℕ)
    (w : LownerFormulaWindow) : LownerArmReadKey :=
  let floorOf (l : ℕ) := index.floors[l]?.getD 0
  let offset (l : ℕ) : ℤ := (if w.cutBelow l then 1 else 0) - floorOf l
  let bounds := lownerWindowLabelBounds w 0 1 (floorOf 0) (floorOf 1)
  ⟨bounds.lower, bounds.upper, src.map offset,
    heads.foldl (fun stop l => min stop ((1 : ℤ) - offset l).toNat) bounds.upper⟩

def forceDigit {β : Type} (d : AffineDigit) (next : AffineDigit → β) : β :=
  forceInt d.value.1 fun a => forceInt d.value.2 fun b =>
    forceInt d.derivative.1 fun c => forceInt d.derivative.2 fun e =>
      next ⟨(a, b), (c, e)⟩

/-- A structural scan with the accumulator forced before each transition.
This keeps the exact digit prefix visible to kernel reduction. -/
def affineScan (step : AffineDigit → ℕ → AffineDigit) (total : AffineDigit) :
    List ℕ → List AffineDigit
  | [] => [total]
  | k :: ks => total :: forceDigit (step total k) fun next => affineScan step next ks

def affinePrefix (n d dh : ℕ) (t : AffineTerm) : List AffineDigit :=
  let a : TwoCoefficients :=
    (t.weight.1.num * (dh / t.weight.1.den : ℕ), t.weight.2.num * (dh / t.weight.2.den : ℕ))
  affineScan (fun total k =>
    let f := t.phase.den * k + t.phase.num.natAbs
    let value := scaleCoeffs ((d / f : ℕ) * t.phase.den) a
    let derivative := scaleCoeffs (-((d / (f * f) : ℕ) * t.phase.den ^ 2 : ℤ)) a
    total.plus ⟨value, derivative⟩) AffineDigit.zero (List.range n)

/-- The actual counted period bounds of a window (copy of `armCountedWindowBounds`). -/
def armCountedWindowBounds (i : LownerFormulaIndex) (w : LownerFormulaWindow) : LownerLabelBounds :=
  lownerWindowLabelBounds w 0 1 (i.floors[0]?.getD 0) (i.floors[1]?.getD 0)

def affineWindowTermDigit (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) (src : AffineTerm) : AffineDigit :=
  let f := i.floors[src.label]?.getD 0
  let k := lownerArmDigitCount w src.label j a.geometry.periods f
  ((affinePrefix a.geometry.periods (affineDigitScale a) (affineWeightDenominator a.terms) src)[k]?).getD
    AffineDigit.zero

/-- The digit sum at a window label, before the same list is packed into
the strict producer's rows and columns. -/
def affineWindowDigitAt (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) : AffineDigit :=
  a.terms.foldl (fun total src => total.plus (affineWindowTermDigit a i w j src)) AffineDigit.zero

def affineWindowKeyAt (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) : LownerArmReadKey :=
  affineWindowKey i (a.geometry.heads.map LownerArmHead.label) (a.terms.map AffineTerm.label) w

def affineRawWindowDigit (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) : AffineDigit :=
  if j < (armCountedWindowBounds i w).upper then affineWindowDigitAt a i w j else AffineDigit.zero

def affineRawWindowLoad (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) : Normal × Normal :=
  (Normal.ofList [((affineDigitScale a * affineWeightDenominator a.terms : ℕ) : ℤ)],
    normalAffine (affineRawWindowDigit a i w j).value)

def affineRawWindowEntry (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j k : ℕ) : Normal :=
  if j = k then normalAffine (affineRawWindowDigit a i w j).derivative
  else
    let v := subCoeffs (affineRawWindowDigit a i w k).value (affineRawWindowDigit a i w j).value
    let gap := (k : ℤ) - (j : ℤ)
    normalAffine (v.1 / gap, v.2 / gap)

/-- The actual packed affine window after exposing its strict digit scan.
This uses the canonical parity labels, before their physical transpose. -/
def affineRawWindowFrame (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) : LownerJointFrame Normal :=
  let b := armCountedWindowBounds i w
  ⟨(b.labels 1).map (affineRawWindowLoad a i w),
    (b.labels 0).map fun j =>
      ⟨affineRawWindowLoad a i w j, (b.labels 1).map (affineRawWindowEntry a i w j)⟩⟩

def affineRawWindowEarly (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (rows cols : List ℕ) : ℕ :=
  (cols.filter fun j => j < (affineWindowKeyAt a i w).earlyStop &&
    rows.all (fun k => affineRawWindowEntry a i w k j == 0)).length

end CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic
