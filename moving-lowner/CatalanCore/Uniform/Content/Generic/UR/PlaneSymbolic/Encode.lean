module

public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Read
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmPhaseReindex
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
public import CatalanCore.Uniform.Content.Machine.Assembly
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr

/-!
# N2: label encoding and the table-form post-read of the generic plane read

Each distinct generic level of a class table gets a natural label; a generic side is written as a
one- or two-vector ℚ side with the same held/level/∞ behaviour, so the template's own post-read
(`lownerArmCandidateForms` with the ∞ form, `lownerWinningTerms`) runs unchanged on a literal table.
Then the generic class terms, the generic plane template and the generic value (design §1.3, §1.4).
-/

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic

open HOL GuardedDensity LownerAffinePoly

/-- Distinct nonzero levels of a class table, first-appearance order (structural fold). -/
def planeSymLevels (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide))) :
    List (LownerAffinePoly × LownerAffinePoly) :=
  (table.flatMap fun e => [e.2.1.shape, e.2.2.shape]).foldl (fun seen s =>
    match s with
    | .level num den =>
      if num.isEmpty || seen.any (fun z => productsEqual num z.2 z.1 den) then seen
      else seen ++ [(num, den)]
    | _ => seen) []

/-- Label 0 for the zero level, 1 + position otherwise. -/
def planeSymLabel (levels : List (LownerAffinePoly × LownerAffinePoly))
    (num den : LownerAffinePoly) : ℕ :=
  if num.isEmpty then 0 else 1 + levels.findIdx (fun z => productsEqual num z.2 z.1 den)

/-- A ℚ side with the generic side's length, early count, held counts at every label,
level, ∞ flag and ∞-held count. -/
def planeSymEncode (levels : List (LownerAffinePoly × LownerAffinePoly)) (s : PlaneSymSide) :
    LownerArmSide :=
  match s.shape with
  | .zero => ⟨List.replicate s.length (0, 0), s.early⟩
  | .level num den =>
      ⟨((1 : ℚ), ((planeSymLabel levels num den : ℕ) : ℚ)) :: List.replicate (s.length - 1) (0, 0),
        s.early⟩
  | .infinity => ⟨((0 : ℚ), (1 : ℚ)) :: List.replicate (s.length - 1) (0, 0), s.early⟩
  | .free =>
      ⟨((1 : ℚ), (0 : ℚ)) :: ((1 : ℚ), (1 : ℚ)) :: List.replicate (s.length - 2) (0, 0), s.early⟩

def planeSymEncodeTable (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide))) :
    List (LownerArmReadKey × (LownerArmSide × LownerArmSide)) :=
  let levels := planeSymLevels table
  table.map fun e => (e.1, (planeSymEncode levels e.2.1, planeSymEncode levels e.2.2))

/-- `lownerArmIndicesTerms`'s body at order one with the read table supplied (UR copy of the row-19
`r19IndicesTermsWith` pattern; UR cannot import Root). -/
def lownerArmIndicesTermsOfTable (debit : ℚ) (indices : List LownerFormulaIndex)
    (key : LownerFormulaIndex → LownerFormulaWindow → LownerArmReadKey)
    (table : List (LownerArmReadKey × (LownerArmSide × LownerArmSide))) :
    List GuardedAffineInterval :=
  indices.flatMap fun i =>
    let counts := i.groups.windows.map fun w =>
      lownerApplyWindowRead true w
        (((table.find? fun e => decide (e.1 = key i w)).map Prod.snd).getD (⟨[], 0⟩, ⟨[], 0⟩))
    lownerWinningTerms i.band (lownerArmCandidateForms debit counts)

def planeGenericIndices (a : LownerAffineClass) : List LownerFormulaIndex :=
  lownerLiveIndices a.geometry.lowerEnd a.geometry.upperEnd a.geometry.cuts []

def planeGenericKey (a : LownerAffineClass) (i : LownerFormulaIndex) (w : LownerFormulaWindow) :
    LownerArmReadKey :=
  affineWindowKey i (a.geometry.heads.map LownerArmHead.label) (a.terms.map AffineTerm.label) w

def planeGenericKeys (a : LownerAffineClass) : List LownerArmReadKey :=
  ((planeGenericIndices a).flatMap fun i => i.groups.windows.map (planeGenericKey a i)).eraseDups

def planeGenericSources (a : LownerAffineClass) : List (List AffineDigit) :=
  a.terms.map (affinePrefix a.geometry.periods (affineDigitScale a) (affineWeightDenominator a.terms))

def planeGenericRead (a : LownerAffineClass) (k : LownerArmReadKey) :
    Option (PlaneSymSide × PlaneSymSide) :=
  planeSymWindowRead a.geometry.periods (affineDigitScale a * affineWeightDenominator a.terms)
    (planeGenericSources a) k


def planeGenericTable (a : LownerAffineClass) :
    Option (List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide))) :=
  ((planeGenericKeys a).mapM (planeGenericRead a)).map fun reads => (planeGenericKeys a).zip reads

/-- The template's own post-read on the encoded generic table. Same debit and first piece
as `LownerArmClass.simpleTerms` (UR/LownerArmSimple). -/
def planeGenericClassTermsOfTable (a : LownerAffineClass)
    (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide))) :
    List GuardedAffineInterval :=
  let debit := -2 * (1 + a.geometry.sigma)
  ⟨0, a.geometry.lowerEnd, debit, 0⟩ ::
    lownerArmIndicesTermsOfTable debit (planeGenericIndices a) (planeGenericKey a)
      (planeSymEncodeTable table)

def planeGenericClassTerms (a : LownerAffineClass) : Option (List GuardedAffineInterval) :=
  (planeGenericTable a).map (planeGenericClassTermsOfTable a)

/-- The inputs that determine a unit phase (copy of `LownerAffineUnitInputs`). -/
structure PlaneUnitInputs where
  geom : LownerSimpleInputs
  digitScale : ℕ
  terms : List (ℕ × ℚ × ℚ × ℚ)
  deriving DecidableEq

def LownerAffineClass.unitInputs (a : LownerAffineClass) : PlaneUnitInputs :=
  ⟨a.geometry.simpleInputs, affineDigitScale a,
    a.terms.map (fun t => (t.label, t.phase, t.weight.1, t.weight.2))⟩

/-- Phase sharing (pattern of `LownerAffineClass.parts_eq_of_unitInputs`). -/
theorem planeGenericClassTerms_eq_of_unitInputs (a b : LownerAffineClass)
    (h : a.unitInputs = b.unitInputs) : planeGenericClassTerms a = planeGenericClassTerms b := by
  have hG := congrArg PlaneUnitInputs.geom h
  have hD := congrArg PlaneUnitInputs.digitScale h
  have hT := congrArg (fun d => d.terms.map
    (fun t => (⟨t.1, t.2.1, t.2.2⟩ : AffineTerm))) h
  have hTerms : a.terms = b.terms := by
    have heta (c : AffineTerm) : (⟨c.label, c.phase, c.weight.1, c.weight.2⟩ : AffineTerm) = c := by
      cases c
      rfl
    simpa only [LownerAffineClass.unitInputs, List.map_map, Function.comp_def, heta,
      List.map_id'] using hT
  have hs := congrArg LownerSimpleInputs.sigma hG
  have hL := congrArg LownerSimpleInputs.lower hG
  have hH := congrArg LownerSimpleInputs.upper hG
  have hN := congrArg LownerSimpleInputs.periods hG
  have hLabel := congrArg LownerSimpleInputs.labels hG
  have hCuts : a.geometry.cuts = b.geometry.cuts := by
    have hh := congrArg (fun d => d.cuts.map (fun c => (⟨c.1, c.2.1, c.2.2⟩ : LownerCutSource))) hG
    have heta (c : LownerCutSource) : (⟨c.label, c.slope, c.intercept⟩ : LownerCutSource) = c := by
      cases c
      rfl
    simpa only [LownerAffineClass.unitInputs, LownerArmClass.simpleInputs, List.map_map,
      Function.comp_def, heta, List.map_id'] using hh
  change affineDigitScale a = affineDigitScale b at hD
  change a.geometry.sigma = b.geometry.sigma at hs
  change a.geometry.lowerEnd = b.geometry.lowerEnd at hL
  change a.geometry.upperEnd = b.geometry.upperEnd at hH
  change a.geometry.periods = b.geometry.periods at hN
  change a.geometry.heads.map LownerArmHead.label = b.geometry.heads.map LownerArmHead.label at hLabel
  have hIdx : planeGenericIndices a = planeGenericIndices b := by
    unfold planeGenericIndices
    rw [hL, hH, hCuts]
  have hKey : planeGenericKey a = planeGenericKey b := by
    funext i w
    unfold planeGenericKey
    rw [hLabel, hTerms]
  have hRead : planeGenericRead a = planeGenericRead b := by
    funext k
    unfold planeGenericRead planeGenericSources
    rw [hN, hD, hTerms]
  have hKeys : planeGenericKeys a = planeGenericKeys b := by
    unfold planeGenericKeys
    rw [hIdx, hKey]
  have hTable : planeGenericTable a = planeGenericTable b := by
    unfold planeGenericTable
    rw [hKeys, hRead]
  have hOf : planeGenericClassTermsOfTable a = planeGenericClassTermsOfTable b := by
    funext table
    unfold planeGenericClassTermsOfTable
    rw [hs, hL, hIdx, hKey]
  unfold planeGenericClassTerms
  rw [hTable, hOf]

/-- The generated `GExpr` of one guarded interval (copy of `affineGInterval`). -/
def planeGInterval (t : GuardedAffineInterval) : GExpr :=
  .choose (armGWindow t.lower t.upper) (armGLine ⟨t.intercept, t.slope⟩) armGZero

end CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic

/-- Coefficient-free skeleton: same shifts, orders, modes, stride, depth; each collected weight
replaced by 1. Read only for the closed start marker, the mode offsets and the window,
none of which reads a coefficient value except through the denominator (which is 1). -/
def CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmAffineDesign.skeleton
    (A : CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmAffineDesign) :
    CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign :=
  ⟨A.collectedTerms.map fun t => (t.1, t.2.1, 1), A.modes, A.stride, A.depth⟩

namespace CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic

open HOL GuardedDensity

def planeGenericCounted (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (u : ℕ) : GExpr :=
  armGSum (((planeGenericClassTerms (lownerAffineClass A M u)).getD []).map planeGInterval)

/-- `translatedClosedTemplate`'s order-one shape with the counted base replaced by the generic
one; for one mode it is literally the shape of `orderOneSortedExpression`. -/
def planeGenericTemplate (A : TranslatedArmAffineDesign) (u : ℕ) : GExpr :=
  .add
    (match A.modes.map (fun M => GExpr.add (planeGenericCounted A M u)
        (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩ ⟨-(armHigherDebit A.skeleton M : ℚ), .constant 1⟩))
      with
      | [] => armGZero
      | E :: Es => Es.foldl GExpr.min E)
    (.choose (translatedPeriodGuard (translatedClosedStart A.skeleton)) armGZero armGZero)

/-- The generic value. Refuses unless every class read succeeded, so a success of this
definition carries the success of every symbolic read. -/
def planeGenericValue (A : TranslatedArmAffineDesign) : Option ClosedExpr :=
  if A.modes.all (fun M => (lownerArmUnits A.shifts).all fun u =>
      (planeGenericClassTerms (lownerAffineClass A M u)).isSome) then
    classIntegrateC (lownerArmConductor A.shifts) (planeGenericTemplate A) (translatedWindow A.skeleton)
  else none

end CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic
