module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineWindowNative
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineWindowNative
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula

public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL LownerAffinePoly

private def affineWindowKeyAt (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) : LownerArmReadKey :=
  affineWindowKey i (a.geometry.heads.map LownerArmHead.label) (a.terms.map AffineTerm.label) w

private def affineRawWindowDigit (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) : AffineDigit :=
  if j < (armCountedWindowBounds i w).upper then affineWindowDigitAt a i w j else AffineDigit.zero

private def affineRawWindowLoad (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) : Normal × Normal :=
  (Normal.ofList [((affineDigitScale a * affineWeightDenominator a.terms : ℕ) : ℤ)],
    normalAffine (affineRawWindowDigit a i w j).value)

private def affineRawWindowEntry (a : LownerAffineClass) (i : LownerFormulaIndex)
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

private def affineRawWindowEarly (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (rows cols : List ℕ) : ℕ :=
  (cols.filter fun j => j < (affineWindowKeyAt a i w).earlyStop &&
    rows.all (fun k => affineRawWindowEntry a i w k j == 0)).length

private theorem affine_zip_fold (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) (ts : List AffineTerm) (z : AffineDigit) :
    ((ts.map (affinePrefix a.geometry.periods (affineDigitScale a) (affineWeightDenominator a.terms))).zip
      (ts.map fun t =>
        (if w.cutBelow t.label then (1 : ℤ) else 0) - i.floors[t.label]?.getD 0)).foldl
      (fun total (digitsAt, offset) =>
        total.plus (digitsAt[min a.geometry.periods ((j : ℤ) + offset).toNat]?.getD AffineDigit.zero)) z =
    ts.foldl (fun total t => total.plus (affineWindowTermDigit a i w j t)) z := by
  induction ts generalizing z with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.foldl_cons, List.foldl_cons]
    have he : (j : ℤ) + ((if w.cutBelow t.label then (1 : ℤ) else 0) - i.floors[t.label]?.getD 0) =
        (j : ℤ) - i.floors[t.label]?.getD 0 + (if w.cutBelow t.label then (1 : ℤ) else 0) := by ring
    dsimp only
    rw [he, ih]
    rfl

/-- The strict reader reports the moment summaries of the actual raw
window, with the original early-axis test. -/
theorem affineWindowRead_exact (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) :
    let b := armCountedWindowBounds i w
    affineWindowRead a.geometry.periods (affineDigitScale a * affineWeightDenominator a.terms)
      (a.terms.map (affinePrefix a.geometry.periods (affineDigitScale a) (affineWeightDenominator a.terms)))
      (affineWindowKeyAt a i w) =
      (lownerAffineJointRead (affineRawWindowFrame a i w)).map (fun (c, r) =>
        (affineSide c (affineRawWindowEarly a i w (b.labels 0) (b.labels 1)),
          affineSide r (affineRawWindowEarly a i w (b.labels 1) (b.labels 0)))) := by
  dsimp only
  unfold affineWindowRead
  rw [forceDigits_eq]
  let b := armCountedWindowBounds i w
  let raw := (List.range b.upper).map (affineWindowDigitAt a i w)
  have hRaw :
      ((List.range (affineWindowKeyAt a i w).upper).map fun j =>
        ((a.terms.map (affinePrefix a.geometry.periods (affineDigitScale a)
          (affineWeightDenominator a.terms))).zip (affineWindowKeyAt a i w).offsets).foldl
          (fun total (digitsAt, offset) =>
            total.plus (digitsAt[min a.geometry.periods ((j : ℤ) + offset).toNat]?.getD AffineDigit.zero))
          AffineDigit.zero) = raw := by
    have hU : (affineWindowKeyAt a i w).upper = b.upper := rfl
    rw [hU]
    apply List.map_congr_left
    intro j _
    simpa only [affineWindowKeyAt, affineWindowKey, List.map_map, Function.comp_def, affineWindowDigitAt]
      using affine_zip_fold a i w j a.terms AffineDigit.zero
  simp only [hRaw]
  have hd (j : ℕ) : raw[j]?.getD AffineDigit.zero = affineRawWindowDigit a i w j := by
    change raw[j]?.getD AffineDigit.zero = if j < b.upper then affineWindowDigitAt a i w j else AffineDigit.zero
    by_cases hj : j < b.upper
    · have hj' : j < (List.range b.upper).length := by simpa only [List.length_range] using hj
      rw [show raw[j]? = some (affineWindowDigitAt a i w j) from by
        simp only [raw, List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem_range, Option.map_some]]
      simp only [hj, ite_true, Option.getD_some]
    · rw [show raw[j]? = none from by
        apply List.getElem?_eq_none
        simpa only [raw, List.length_map, List.length_range] using Nat.le_of_not_gt hj]
      simp only [hj, ite_false, Option.getD_none]
  simp only [hd]
  change (do
    let (c, r) ← lownerAffineJointRead (affineRawWindowFrame a i w)
    pure (affineSide c (affineRawWindowEarly a i w (b.labels 0) (b.labels 1)),
      affineSide r (affineRawWindowEarly a i w (b.labels 1) (b.labels 0)))) = _
  cases lownerAffineJointRead (affineRawWindowFrame a i w) <;> rfl

#print axioms affineWindowRead_exact

end CatalanCore.Uniform.Content.Generic.UR
