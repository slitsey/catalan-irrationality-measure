module

public import CatalanCore.Uniform.Content.Generic.UR.LownerChi3PureUnitOne
public import CatalanCore.Uniform.Content.Generic.UR.LownerChi3PureUnitFive

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace CatalanCore.Uniform.Content.Generic.UR

private def scaleDirectInterval (s : ℚ) (t : GuardedAffineInterval) :
    GuardedAffineInterval :=
  { t with intercept := t.intercept / s, slope := t.slope / s }

private theorem scaleDirectInterval_value (s : ℚ) (t : GuardedAffineInterval) :
    (scaleDirectInterval s t).value .direct = t.value .direct / s := by
  change (if t.lower < t.upper then
      GuardedCoordinate.direct.primitive (t.intercept / s) (t.slope / s) t.upper -
        GuardedCoordinate.direct.primitive (t.intercept / s) (t.slope / s) t.lower
      else 0) =
    (if t.lower < t.upper then
      GuardedCoordinate.direct.primitive t.intercept t.slope t.upper -
        GuardedCoordinate.direct.primitive t.intercept t.slope t.lower
      else 0) / s
  by_cases h : t.lower < t.upper
  · simp only [ite_eq_left h, GuardedCoordinate.primitive]
    ring
  · simp only [ite_eq_right h, zero_div]

private theorem guardedDirectValue_scale (s : ℚ) (ts : List GuardedAffineInterval) :
    guardedAffineValue .direct (ts.map (scaleDirectInterval s)) =
      guardedAffineValue .direct ts / s := by
  induction ts with
  | nil => simp [guardedAffineValue]
  | cons t ts ih =>
    change (scaleDirectInterval s t).value .direct +
        guardedAffineValue .direct (ts.map (scaleDirectInterval s)) =
      (t.value .direct + guardedAffineValue .direct ts) / s
    rw [scaleDirectInterval_value, ih, add_div]

private theorem guardedDirectValue_append (ts us : List GuardedAffineInterval) :
    guardedAffineValue .direct (ts ++ us) =
      guardedAffineValue .direct ts + guardedAffineValue .direct us := by
  simp [guardedAffineValue, List.map_append, List.sum_append]

private theorem value_flatMap_scaled (s : ℚ) (units : List ℕ)
    (pieces : ℕ → List GuardedAffineInterval) :
    guardedAffineValue .direct (units.flatMap (fun u => (pieces u).map (scaleDirectInterval s))) =
      (units.map fun u => guardedAffineValue .direct (pieces u)).sum / s := by
  induction units with
  | nil => simp [guardedAffineValue]
  | cons u us ih =>
    simp only [List.flatMap_cons, guardedDirectValue_append, guardedDirectValue_scale,
      List.map_cons, List.sum_cons, ih, add_div]

/-- Unit averaging is the sum of the class values divided by the number of units.
    The array of local reads is never unfolded to assemble a root value. -/
theorem lownerArmUnitAverage_value (units : List ℕ)
    (pieces : ℕ → List GuardedAffineInterval) :
    guardedAffineValue .direct (lownerArmUnitAverage units pieces) =
      (units.map fun u => guardedAffineValue .direct (pieces u)).sum / (units.length : ℚ) :=
  value_flatMap_scaled _ units pieces


open CatalanCore.Uniform.Content.Generic.HOL

/-- Assemble the public value of a simple one-mode, two-unit design without
    reducing either class computation. -/
theorem armLambdaFormula_of_two_unit_values (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u v : ℕ) (a b : ℚ)
    (hCovers : D.Covers) (hModes : D.modes = [M])
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true)
    (hUnits : lownerArmUnits D.shifts = [u, v])
    (hu : guardedAffineValue .direct (lownerArmClass D M u).simpleTerms = a)
    (hv : guardedAffineValue .direct (lownerArmClass D M v).simpleTerms = b) :
    armLambdaFormula D = some ⟨(a + b) / 2, [], [], [], []⟩ := by
  have hTerms : armLambdaTerms D = translatedArmSimpleModeTerms D M := by
    rw [armLambdaTerms, hModes]
    change translatedArmModeTerms D M = _
    rw [translatedArmModeTerms, ite_eq_left hSimple]
  have hRate : guardedAffineValue .direct (armLambdaTerms D) = (a + b) / 2 := by
    rw [hTerms, translatedArmSimpleModeTerms, lownerArmUnitAverage_value, hUnits]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hu, hv]
    rfl
  simp only [armLambdaFormula, ite_eq_left hCovers, hRate]

end CatalanCore.Uniform.Content.Generic.UR

namespace CatalanCore.Uniform.ClassD

open CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR

set_option profiler true in
set_option profiler.threshold 1 in
/-- The exact signed coefficient of the pure-curve L(2,χ₋₃) moving-arm design from the two independent kernel leaves. -/
theorem chi3PureArmLambdaFormula :
    armLambdaFormula chi3PureTranslatedArm =
      some ⟨(let pair : List ℤ := raw_ints% [-874042258636152223, 235743699218227200]
             Rat.divInt (pair.getD 0 0) (pair.getD 1 1)), [], [], [], []⟩ := by
  let M : TranslatedArmMode := chi3PureTranslatedArm.modes.headD ⟨0, []⟩
  let a : ℚ :=
    let pair : List ℤ := raw_ints% [-127553476792789, 37598676111360]
    Rat.divInt (pair.getD 0 0) (pair.getD 1 1)
  let b : ℚ :=
    let pair : List ℤ := raw_ints% [-43310386270621, 10766518963200]
    Rat.divInt (pair.getD 0 0) (pair.getD 1 1)
  have hCovers : chi3PureTranslatedArm.Covers := by decide +kernel
  have hModes : chi3PureTranslatedArm.modes = [M] := rfl
  have hSimple : chi3PureTranslatedArm.collectedTerms.all (fun t => t.2.1 == 1) = true := by
    decide +kernel
  have hUnits : lownerArmUnits chi3PureTranslatedArm.shifts = [1, 5] := by
    decide +kernel
  have hVal : (a + b) / 2 =
      (let pair : List ℤ := raw_ints% [-874042258636152223, 235743699218227200]
       Rat.divInt (pair.getD 0 0) (pair.getD 1 1)) := by
    decide +kernel
  have h := armLambdaFormula_of_two_unit_values chi3PureTranslatedArm M 1 5 a b
    hCovers hModes hSimple hUnits chi3PureArmUnitOne chi3PureArmUnitFive
  rw [hVal] at h
  exact h

#print axioms lownerArmUnitAverage_value
#print axioms armLambdaFormula_of_two_unit_values
#print axioms chi3PureArmLambdaFormula

end CatalanCore.Uniform.ClassD
