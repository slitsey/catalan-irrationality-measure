module

public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Read
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineWindowNative
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow

/-!
# Regression: the copied frame of `PlaneSymbolic/Frame.lean` equals the original

The plane chain never imports this module.  Every copied definition is shown equal to the
original under the structure maps `toOld*`.
-/

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic

open HOL LownerAffinePoly

def toOldTerm (t : PlaneSymbolic.AffineTerm) : UR.AffineTerm := ⟨t.label, t.phase, t.weight⟩

def toOldDigit (d : PlaneSymbolic.AffineDigit) : UR.AffineDigit := ⟨d.value, d.derivative⟩

def toOldClass (a : PlaneSymbolic.LownerAffineClass) : UR.LownerAffineClass :=
  ⟨a.geometry, a.terms.map toOldTerm⟩

theorem toOldDigit_plus (a b : PlaneSymbolic.AffineDigit) :
    toOldDigit (a.plus b) = (toOldDigit a).plus (toOldDigit b) := rfl

theorem toOldDigit_zero : toOldDigit PlaneSymbolic.AffineDigit.zero = UR.AffineDigit.zero := rfl

theorem lownerAffineClass_eq (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (u : ℕ) :
    toOldClass (PlaneSymbolic.lownerAffineClass A M u) = UR.lownerAffineClass A M u := by
  unfold toOldClass PlaneSymbolic.lownerAffineClass UR.lownerAffineClass
  simp only [List.map_filterMap, Function.comp_def, Option.map_map]
  rfl

theorem affineLcmRange_eq (n : ℕ) : PlaneSymbolic.affineLcmRange n = UR.affineLcmRange n := rfl

theorem affineWeightDenominator_eq (ts : List PlaneSymbolic.AffineTerm) :
    PlaneSymbolic.affineWeightDenominator ts = UR.affineWeightDenominator (ts.map toOldTerm) := by
  unfold PlaneSymbolic.affineWeightDenominator UR.affineWeightDenominator
  generalize 1 = d
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih => exact ih _

theorem affineDigitScale_eq (a : PlaneSymbolic.LownerAffineClass) :
    PlaneSymbolic.affineDigitScale a = UR.affineDigitScale (toOldClass a) := rfl

theorem affineWindowKey_eq (index : LownerFormulaIndex) (heads src : List ℕ)
    (w : LownerFormulaWindow) :
    PlaneSymbolic.affineWindowKey index heads src w = UR.affineWindowKey index heads src w := rfl

theorem affineScan_map (step : PlaneSymbolic.AffineDigit → ℕ → PlaneSymbolic.AffineDigit)
    (step' : UR.AffineDigit → ℕ → UR.AffineDigit)
    (h : ∀ d k, toOldDigit (step d k) = step' (toOldDigit d) k)
    (total : PlaneSymbolic.AffineDigit) (ks : List ℕ) :
    (PlaneSymbolic.affineScan step total ks).map toOldDigit =
      UR.affineScan step' (toOldDigit total) ks := by
  rw [UR.affineScan_eq]
  induction ks generalizing total with
  | nil => simp [PlaneSymbolic.affineScan]
  | cons k ks ih =>
    simp only [PlaneSymbolic.affineScan, PlaneSymbolic.forceDigit_eq, List.map_cons,
      List.scanl_cons, h, ih]

theorem affinePrefix_eq (n d dh : ℕ) (t : PlaneSymbolic.AffineTerm) :
    (PlaneSymbolic.affinePrefix n d dh t).map toOldDigit =
      UR.affinePrefix n d dh (toOldTerm t) := by
  unfold PlaneSymbolic.affinePrefix UR.affinePrefix
  exact affineScan_map _ _ (fun d k => rfl) _ _

theorem affineWindowTermDigit_eq (a : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) (src : PlaneSymbolic.AffineTerm) :
    toOldDigit (PlaneSymbolic.affineWindowTermDigit a i w j src) =
      UR.affineWindowTermDigit (toOldClass a) i w j (toOldTerm src) := by
  have hp : (PlaneSymbolic.affinePrefix a.geometry.periods (PlaneSymbolic.affineDigitScale a)
      (PlaneSymbolic.affineWeightDenominator a.terms) src).map toOldDigit =
      UR.affinePrefix a.geometry.periods (UR.affineDigitScale (toOldClass a))
        (UR.affineWeightDenominator (toOldClass a).terms) (toOldTerm src) := by
    rw [affinePrefix_eq, affineWeightDenominator_eq]
    rfl
  have hget : ∀ (L : List PlaneSymbolic.AffineDigit) (k : ℕ),
      toOldDigit (L[k]?.getD PlaneSymbolic.AffineDigit.zero) =
        (L.map toOldDigit)[k]?.getD UR.AffineDigit.zero := by
    intro L k
    simp only [List.getElem?_map]
    cases L[k]? <;> rfl
  unfold PlaneSymbolic.affineWindowTermDigit UR.affineWindowTermDigit
  exact (hget _ _).trans (congrArg (fun P => P[lownerArmDigitCount w src.label j a.geometry.periods
    (i.floors[src.label]?.getD 0)]?.getD UR.AffineDigit.zero) hp)

theorem affineWindowDigitAt_eq (a : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) :
    toOldDigit (PlaneSymbolic.affineWindowDigitAt a i w j) =
      UR.affineWindowDigitAt (toOldClass a) i w j := by
  have key : ∀ (ts : List PlaneSymbolic.AffineTerm) (z : PlaneSymbolic.AffineDigit),
      toOldDigit (ts.foldl (fun total src =>
        total.plus (PlaneSymbolic.affineWindowTermDigit a i w j src)) z) =
      ts.foldl (fun total src => total.plus
        (UR.affineWindowTermDigit (toOldClass a) i w j (toOldTerm src))) (toOldDigit z) := by
    intro ts
    induction ts with
    | nil => intro z; rfl
    | cons t ts ih =>
      intro z
      simp only [List.foldl_cons]
      rw [ih, toOldDigit_plus, affineWindowTermDigit_eq]
  unfold PlaneSymbolic.affineWindowDigitAt UR.affineWindowDigitAt
  change _ = (a.terms.map toOldTerm).foldl _ _
  rw [List.foldl_map]
  exact key a.terms PlaneSymbolic.AffineDigit.zero

theorem affineWindowKeyAt_eq (a : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) :
    PlaneSymbolic.affineWindowKeyAt a i w = UR.affineWindowKeyAt (toOldClass a) i w := by
  unfold PlaneSymbolic.affineWindowKeyAt UR.affineWindowKeyAt
  change _ = UR.affineWindowKey i _ ((a.terms.map toOldTerm).map UR.AffineTerm.label) w
  rw [List.map_map]
  rfl

theorem armCountedWindowBounds_eq (i : LownerFormulaIndex) (w : LownerFormulaWindow) :
    PlaneSymbolic.armCountedWindowBounds i w = UR.armCountedWindowBounds i w := rfl

theorem affineRawWindowDigit_eq (a : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) :
    toOldDigit (PlaneSymbolic.affineRawWindowDigit a i w j) =
      UR.affineRawWindowDigit (toOldClass a) i w j := by
  unfold PlaneSymbolic.affineRawWindowDigit UR.affineRawWindowDigit
  by_cases h : j < (UR.armCountedWindowBounds i w).upper
  · simp only [armCountedWindowBounds_eq, h, ite_true, affineWindowDigitAt_eq]
  · simp only [armCountedWindowBounds_eq, h, ite_false]
    rfl

theorem affineRawWindowLoad_eq (a : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) :
    PlaneSymbolic.affineRawWindowLoad a i w j = UR.affineRawWindowLoad (toOldClass a) i w j := by
  unfold PlaneSymbolic.affineRawWindowLoad UR.affineRawWindowLoad
  rw [← affineRawWindowDigit_eq, affineDigitScale_eq]
  have : PlaneSymbolic.affineWeightDenominator a.terms =
      UR.affineWeightDenominator (toOldClass a).terms := affineWeightDenominator_eq a.terms
  rw [this]
  rfl

theorem affineRawWindowEntry_eq (a : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j k : ℕ) :
    PlaneSymbolic.affineRawWindowEntry a i w j k =
      UR.affineRawWindowEntry (toOldClass a) i w j k := by
  unfold PlaneSymbolic.affineRawWindowEntry UR.affineRawWindowEntry
  rw [← affineRawWindowDigit_eq, ← affineRawWindowDigit_eq]
  rfl

/-- The copied symbolic window frame is the original. -/
theorem affineRawWindowFrame_eq (a : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) :
    PlaneSymbolic.affineRawWindowFrame a i w = UR.affineRawWindowFrame (toOldClass a) i w := by
  have hL : PlaneSymbolic.affineRawWindowLoad a i w = UR.affineRawWindowLoad (toOldClass a) i w :=
    funext fun j => affineRawWindowLoad_eq a i w j
  have hE : PlaneSymbolic.affineRawWindowEntry a i w = UR.affineRawWindowEntry (toOldClass a) i w :=
    funext fun j => funext fun k => affineRawWindowEntry_eq a i w j k
  unfold PlaneSymbolic.affineRawWindowFrame UR.affineRawWindowFrame
  simp only [armCountedWindowBounds_eq, hL, hE]

theorem affineRawWindowEarly_eq (a : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (rows cols : List ℕ) :
    PlaneSymbolic.affineRawWindowEarly a i w rows cols =
      UR.affineRawWindowEarly (toOldClass a) i w rows cols := by
  unfold PlaneSymbolic.affineRawWindowEarly UR.affineRawWindowEarly
  have hE : PlaneSymbolic.affineRawWindowEntry a i w = UR.affineRawWindowEntry (toOldClass a) i w :=
    funext fun j => funext fun k => affineRawWindowEntry_eq a i w j k
  simp only [affineWindowKeyAt_eq, hE]

#print axioms lownerAffineClass_eq
#print axioms affinePrefix_eq
#print axioms affineRawWindowFrame_eq
#print axioms affineRawWindowEarly_eq
#print axioms affineWeightDenominator_eq

end CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic
