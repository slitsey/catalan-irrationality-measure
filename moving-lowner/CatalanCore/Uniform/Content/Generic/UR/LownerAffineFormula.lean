module

public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmAffineDesign
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineJointRead
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmSortedValueParts
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSorted
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL LownerAffinePoly
open CatalanCore.Linalg.PackedMatrix (forceNat)

private abbrev TwoCoefficients := ℤ × ℤ

private structure AffineDigit where
  value : TwoCoefficients
  derivative : TwoCoefficients

private def plusCoeffs (a b : TwoCoefficients) : TwoCoefficients :=
  (a.1 + b.1, a.2 + b.2)

private def subCoeffs (a b : TwoCoefficients) : TwoCoefficients :=
  (a.1 - b.1, a.2 - b.2)

private def scaleCoeffs (c : ℤ) (a : TwoCoefficients) : TwoCoefficients :=
  (c * a.1, c * a.2)

private def AffineDigit.plus (a b : AffineDigit) : AffineDigit :=
  ⟨plusCoeffs a.value b.value, plusCoeffs a.derivative b.derivative⟩

private def AffineDigit.zero : AffineDigit := ⟨(0, 0), (0, 0)⟩

private def normalAffine (a : TwoCoefficients) : Normal :=
  Normal.ofList [a.1, a.2]

private structure AffineTerm where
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

private def affineLcmRange (n : ℕ) : ℕ :=
  (List.range n).foldl (fun d i => d.lcm (i + 1)) 1

private def affineWeightDenominator (terms : List AffineTerm) : ℕ :=
  terms.foldl (fun d t => (d.lcm t.weight.1.den).lcm t.weight.2.den) 1

private def affineDigitScale (a : LownerAffineClass) : ℕ :=
  let n := a.geometry.periods
  let q := a.geometry.heads.foldl (fun q h => max q h.shift.den) 1
  let b := ⌈a.geometry.upper / a.geometry.lowerEnd⌉₊
  (affineLcmRange (q * n)) ^ 2 * affineLcmRange b

private def affineWindowKey (index : LownerFormulaIndex) (heads src : List ℕ)
    (w : LownerFormulaWindow) : LownerArmReadKey :=
  let floorOf (l : ℕ) := index.floors[l]?.getD 0
  let offset (l : ℕ) : ℤ := (if w.cutBelow l then 1 else 0) - floorOf l
  let bounds := lownerWindowLabelBounds w 0 1 (floorOf 0) (floorOf 1)
  ⟨bounds.lower, bounds.upper, src.map offset,
    heads.foldl (fun stop l => min stop ((1 : ℤ) - offset l).toNat) bounds.upper⟩

private structure AffineLevel where
  numerator : Normal
  denominator : Normal

private def AffineLevel.zero : AffineLevel := ⟨0, Normal.ofList [1]⟩

private def AffineLevel.same (a b : AffineLevel) : Bool :=
  productsEqual a.numerator.1 b.denominator.1 b.numerator.1 a.denominator.1

private inductive AffineMomentType
  | allLevels
  | noLevel
  | oneLevel (z : AffineLevel)

private structure AffineSide where
  dimension : ℕ
  early : ℕ
  shape : AffineMomentType

private def affinePairLevel (t : AffineTaggedMoments) : AffineLevel :=
  ⟨t.2.2, t.2.1⟩

private def affineSide (ts : List AffineTaggedMoments) (early : ℕ) : AffineSide :=
  let shape :=
    match ts.find? (fun t => t.2.1 != 0) with
    | none => if ts.all (fun t => t.2.2 == 0) then .allLevels else .noLevel
    | some t =>
      let z := affinePairLevel t
      if ts.all (fun t => (affinePairLevel t).same z) then .oneLevel z else .noLevel
  ⟨ts.length, early, shape⟩

private def AffineSide.level (s : AffineSide) : List AffineLevel :=
  match s.shape with
  | .oneLevel z => [z]
  | _ => []

private def AffineSide.held (s : AffineSide) (z : AffineLevel) : ℕ :=
  match s.shape with
  | .allLevels => s.dimension
  | .noLevel => s.dimension - 1
  | .oneLevel t => if t.same z then s.dimension else s.dimension - 1

private def forceDigit {β : Type} (d : AffineDigit) (next : AffineDigit → β) : β :=
  forceInt d.value.1 fun a => forceInt d.value.2 fun b =>
    forceInt d.derivative.1 fun c => forceInt d.derivative.2 fun e =>
      next ⟨(a, b), (c, e)⟩

private theorem forceDigit_eq {β : Type} (d : AffineDigit) (next : AffineDigit → β) :
    forceDigit d next = next d := by
  rcases d with ⟨⟨a, b⟩, ⟨c, e⟩⟩
  simp [forceDigit, forceInt_eq]

/-- A structural scan with the accumulator forced before each transition.
This keeps the exact digit prefix visible to kernel reduction. -/
private def affineScan (step : AffineDigit → ℕ → AffineDigit) (total : AffineDigit) :
    List ℕ → List AffineDigit
  | [] => [total]
  | k :: ks => total :: forceDigit (step total k) fun next => affineScan step next ks

private theorem affineScan_eq (step : AffineDigit → ℕ → AffineDigit) (total : AffineDigit)
    (ks : List ℕ) : affineScan step total ks = ks.scanl step total := by
  induction ks generalizing total with
  | nil => simp [affineScan]
  | cons k ks ih =>
    rw [affineScan, forceDigit_eq, List.scanl_cons, ih]

private def affinePrefix (n d dh : ℕ) (t : AffineTerm) : List AffineDigit :=
  let a : TwoCoefficients :=
    (t.weight.1.num * (dh / t.weight.1.den : ℕ), t.weight.2.num * (dh / t.weight.2.den : ℕ))
  affineScan (fun total k =>
    let f := t.phase.den * k + t.phase.num.natAbs
    let value := scaleCoeffs ((d / f : ℕ) * t.phase.den) a
    let derivative := scaleCoeffs (-((d / (f * f) : ℕ) * t.phase.den ^ 2 : ℤ)) a
    total.plus ⟨value, derivative⟩) AffineDigit.zero (List.range n)

private def forceDigits {β : Type} : List AffineDigit → (List AffineDigit → β) → β
  | [], next => next []
  | d :: ds, next => forceDigit d fun d =>
    forceDigits ds fun tail => next (d :: tail)

private theorem forceDigits_eq {β : Type} (ds : List AffineDigit) (next : List AffineDigit → β) :
    forceDigits ds next = next ds := by
  induction ds generalizing next with
  | nil => rfl
  | cons d ds ih => simp only [forceDigits, forceDigit_eq, ih]

private def forcePrefixes {β : Type} :
    List (List AffineDigit) → (List (List AffineDigit) → β) → β
  | [], next => next []
  | ds :: src, next => forceDigits ds fun ds =>
    forcePrefixes src fun tail => next (ds :: tail)

private theorem forcePrefixes_eq {β : Type} (src : List (List AffineDigit))
    (next : List (List AffineDigit) → β) : forcePrefixes src next = next src := by
  induction src generalizing next with
  | nil => rfl
  | cons ds src ih => simp only [forcePrefixes, forceDigits_eq, ih]

private def affineWindowRead (n d : ℕ) (sources : List (List AffineDigit))
    (key : LownerArmReadKey) : Option (AffineSide × AffineSide) :=
  let bounds : LownerLabelBounds := ⟨key.lower, key.upper⟩
  let offsets := sources.zip key.offsets
  let digits := (List.range key.upper).map fun j =>
    offsets.foldl (fun total (digitsAt, offset) =>
      total.plus (digitsAt[min n ((j : ℤ) + offset).toNat]?.getD AffineDigit.zero)) AffineDigit.zero
  forceDigits digits fun digits => do
    let digit (j : ℕ) := digits[j]?.getD AffineDigit.zero
    let rows := bounds.labels 0
    let cols := bounds.labels 1
    let load j := (Normal.ofList [(d : ℤ)], normalAffine (digit j).value)
    let entry (i j : ℕ) :=
      if i = j then normalAffine (digit i).derivative
      else
        let v := subCoeffs (digit j).value (digit i).value
        let k := (j : ℤ) - (i : ℤ)
        normalAffine (v.1 / k, v.2 / k)
    let frame : LownerJointFrame Normal :=
      ⟨cols.map load, rows.map fun i => ⟨load i, cols.map (entry i)⟩⟩
    let early (rs cs : List ℕ) :=
      (cs.filter fun j => j < key.earlyStop && rs.all (fun i => entry i j == 0)).length
    let (c, r) ← lownerAffineJointRead frame
    pure (affineSide c (early rows cols), affineSide r (early cols rows))

private structure AffineWindowCount where
  weight : Form
  columns : AffineSide
  rows : AffineSide

private def AffineWindowCount.restricted (c : AffineWindowCount) (z : AffineLevel) : ℕ :=
  let bC := c.columns.held z
  let bR := c.rows.held z
  let early := if z.numerator == 0 then c.columns.early + c.rows.early else 0
  bC + bR - min (min bC bR) (bC + bR - early)

private def affineWeighted (debit : ℚ) (counts : List AffineWindowCount)
    (count : AffineWindowCount → ℕ) : Form :=
  counts.foldl (fun total c =>
    let m : ℚ := count c
    ⟨total.u + m * c.weight.u, total.v + m * c.weight.v⟩) ⟨debit, 0⟩

private def affineCandidateForms (debit : ℚ) (counts : List AffineWindowCount) : List Form :=
  let first := affineWeighted debit counts (fun c => c.columns.dimension + c.rows.dimension)
  let lv := counts.flatMap (fun c => c.columns.level ++ c.rows.level)
  let levels := (lv.foldl
    (fun seen z => if seen.any (AffineLevel.same z) then seen else z :: seen) [AffineLevel.zero]).reverse
  let forms := first :: levels.map (fun z => affineWeighted debit counts (fun c => 2 * c.restricted z))
  (forms.foldl (fun fs f => if fs.any (lownerSameForm f) then fs else f :: fs) []).reverse

private def affineScoreWindows (debit : ℚ) :
    List LownerFormulaIndex → List AffineWindowCount → List GuardedAffineInterval
  | [], _ => []
  | i :: indices, counts =>
    let size := i.groups.windows.length
    lownerWinningTerms i.band (affineCandidateForms debit (counts.take size)) ++
      affineScoreWindows debit indices (counts.drop size)

private def forceCoefficientList {β : Type} : List ℤ → (List ℤ → β) → β
  | [], next => next []
  | z :: zs, next => forceInt z fun u => forceCoefficientList zs fun us => next (u :: us)

private def forceAffineSide {β : Type} (s : AffineSide) (next : AffineSide → β) : β :=
  forceNat s.dimension fun d => forceNat s.early fun early =>
    match s.shape with
    | .allLevels => next ⟨d, early, .allLevels⟩
    | .noLevel => next ⟨d, early, .noLevel⟩
    | .oneLevel z =>
      forceCoefficientList z.numerator.1 fun a => forceCoefficientList z.denominator.1 fun b =>
        next ⟨d, early, .oneLevel ⟨Normal.ofList a, Normal.ofList b⟩⟩

private def forceAffineRead {β : Type} (r : Option (AffineSide × AffineSide))
    (next : Option (AffineSide × AffineSide) → β) : β :=
  match r with
  | none => next none
  | some (c, r) => forceAffineSide c fun c => forceAffineSide r fun r => next (some (c, r))

/-- One sorted exact coefficient read per complete live key. -/
def lownerAffineSliceTerms (a : LownerAffineClass) (indices : List LownerFormulaIndex) :
    Option (List GuardedAffineInterval) :=
  let g := a.geometry
  let headLabels := g.heads.map LownerArmHead.label
  let labels := a.terms.map AffineTerm.label
  forceNat (affineDigitScale a) fun d =>
    forceNat (affineWeightDenominator a.terms) fun dh =>
      forcePrefixes (a.terms.map (affinePrefix g.periods d dh)) fun sources =>
        let key (i : LownerFormulaIndex) := affineWindowKey i headLabels labels
        let debit := -2 * (1 + g.sigma)
        lownerWithKeyedWindows key (lownerIndexedWindows indices) fun windows =>
          lownerWithWindowReads (fun w => Option.map fun (c, r) => ⟨w.2.weight, c, r⟩)
            (affineWindowRead g.periods (d * dh) sources) forceAffineRead
            (lownerWindowLayout Prod.fst lownerReadKeyLE windows) fun counts =>
              ((counts.mapM id) : Option (List AffineWindowCount)).map
                (affineScoreWindows debit indices)

private theorem forceCoefficientList_eq {β : Type} (p : List ℤ) (next : List ℤ → β) :
    forceCoefficientList p next = next p := by
  induction p generalizing next with
  | nil => rfl
  | cons a as ih =>
    simp only [forceCoefficientList, forceInt_eq, ih]

private theorem normal_of_value (a : Normal) : Normal.ofList a.1 = a :=
  Subtype.ext a.property

private theorem forceAffineSide_eq {β : Type} (s : AffineSide) (next : AffineSide → β) :
    forceAffineSide s next = next s := by
  rcases s with ⟨d, e, shape⟩
  cases shape with
  | allLevels => simp [forceAffineSide, CatalanCore.Linalg.PackedMatrix.forceNat_eq]
  | noLevel => simp [forceAffineSide, CatalanCore.Linalg.PackedMatrix.forceNat_eq]
  | oneLevel z =>
    cases z
    simp [forceAffineSide, CatalanCore.Linalg.PackedMatrix.forceNat_eq,
      forceCoefficientList_eq, normal_of_value]

private theorem forceAffineRead_eq {β : Type} (r : Option (AffineSide × AffineSide))
    (next : Option (AffineSide × AffineSide) → β) :
    forceAffineRead r next = next r := by
  cases r with
  | none => rfl
  | some x => cases x; simp [forceAffineRead, forceAffineSide_eq]

/-- The sorted read agrees with a direct read at every occurrence of a
complete key. The reference exposes the same checked polynomial operations. -/
def lownerAffineSliceTermsReference (a : LownerAffineClass) (indices : List LownerFormulaIndex) :
    Option (List GuardedAffineInterval) :=
  let g := a.geometry
  let key := fun i => affineWindowKey i (g.heads.map LownerArmHead.label) (a.terms.map AffineTerm.label)
  let d := affineDigitScale a
  let dh := affineWeightDenominator a.terms
  let src := a.terms.map (affinePrefix g.periods d dh)
  let counts := (lownerIndexedWindows indices).map fun (i, w) =>
    (affineWindowRead g.periods (d * dh) src (key i w)).map fun (c, r) =>
      (⟨w.weight, c, r⟩ : AffineWindowCount)
  ((counts.mapM id) : Option (List AffineWindowCount)).map
    (affineScoreWindows (-2 * (1 + g.sigma)) indices)

theorem lownerAffineSliceTerms_eq_reference (a : LownerAffineClass)
    (indices : List LownerFormulaIndex) :
    lownerAffineSliceTerms a indices = lownerAffineSliceTermsReference a indices := by
  unfold lownerAffineSliceTerms lownerAffineSliceTermsReference
  simp only [CatalanCore.Linalg.PackedMatrix.forceNat_eq, forcePrefixes_eq]
  rw [lownerWithKeyedWindows_eq, lownerWithWindowReads_eq_table _ _ _ forceAffineRead_eq,
    lownerJoinWindowTable_eq]
  simp only [List.map_map, Function.comp_def]

#print axioms lownerAffineSliceTerms_eq_reference

def affineSliceWidth (a : LownerAffineClass) : ℕ :=
  if a.geometry.periods ≤ 9 then 34 else 35

def lownerAffineClassParts (a : LownerAffineClass) : Option (List (List GuardedAffineInterval)) := do
  let g := a.geometry
  let indices := lownerLiveIndices g.lowerEnd g.upperEnd g.cuts []
  let chunks ← (lownerFixedIndexSlices (affineSliceWidth a) indices).mapM (lownerAffineSliceTerms a)
  pure ([⟨0, g.lowerEnd, -2 * (1 + g.sigma), 0⟩] :: chunks)

def affineModeClassTerms (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (u : ℕ) :
    Option (List GuardedAffineInterval) :=
  (lownerAffineClassParts (lownerAffineClass A M u)).map List.flatten

def affineModeTerms (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) :
    Option (List GuardedAffineInterval) := do
  let units := lownerArmUnits A.shifts
  let terms ← units.mapM (affineModeClassTerms A M)
  let d : ℚ := units.length
  pure (terms.flatMap fun pieces =>
    pieces.map fun t => { t with intercept := t.intercept / d, slope := t.slope / d })

/-- The generic point has rational cuts and counts. Only its finite rank and
projective tests use integer polynomials. -/
def armLambdaFormulaGeneric (A : TranslatedArmAffineDesign) : Option ClosedExpr :=
  if A.SimpleCovers then do
    let modes ← A.modes.mapM (affineModeTerms A)
    match modes with
    | [] => none
    | mode :: rest =>
      let first := guardedAffineValue .direct mode
      let least := rest.foldl (fun value next => min value (guardedAffineValue .direct next)) first
      pure ⟨least, [], [], [], []⟩
  else none

end CatalanCore.Uniform.Content.Generic.UR
