module

public import CatalanCore.Uniform.Decay.Class.CurveSignBoundary
public import CatalanCore.Uniform.Decay.Class.CurveSignPairingVertical

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set

inductive VerticalOrientation
  | increasing | decreasing
  deriving DecidableEq

/-- Each level mark refers to a checked comparison on the same normalized bank. -/
structure VerticalCellLevels where
  lower : Nat
  upper : Nat
  level : Nat
  lowerTest : Nat
  upperTest : Nat
  orientation : VerticalOrientation

/-- Check only that the two facts concern the selected level and the correct edges. -/
def checkVerticalCellLabels (data : BoundaryValueData) (cell : VerticalCellLevels) : Bool :=
  match data.comparisons.toList[cell.lowerTest]?, data.comparisons.toList[cell.upperTest]? with
  | some lo, some hi =>
    decide (lo.lhs = cell.lower ∧ lo.rhs = cell.level ∧
      hi.lhs = cell.upper ∧ hi.rhs = cell.level)
  | _, _ => false

/-- Equality at an edge is not classified as an interior crossing. -/
def verticalCellCrosses (data : BoundaryValueData) (cell : VerticalCellLevels) : Bool :=
  match data.comparisons.toList[cell.lowerTest]?, data.comparisons.toList[cell.upperTest]? with
  | some lo, some hi =>
    match cell.orientation with
    | .increasing => decide (lo.relation = .lt ∧ hi.relation = .gt)
    | .decreasing => decide (lo.relation = .gt ∧ hi.relation = .lt)
  | _, _ => false

private theorem ordered_lt_iff {r : Ordering} {x y : ℝ} (h : Ordered r x y) :
    r = .lt ↔ x < y := by
  cases r with
  | lt =>
    change x < y at h
    simp [h]
  | eq =>
    change x = y at h
    simp [h]
  | gt =>
    change y < x at h
    simp [not_lt_of_ge h.le]

private theorem ordered_gt_iff {r : Ordering} {x y : ℝ} (h : Ordered r x y) :
    r = .gt ↔ y < x := by
  cases r with
  | lt =>
    change x < y at h
    simp [not_lt_of_ge h.le]
  | eq =>
    change x = y at h
    simp [h]
  | gt =>
    change y < x at h
    simp [h]

/-- The labels at one fiber give its exact interior crossing decision. The
monotone boundary-trace stage transports these edge signs across each regular strip. -/
theorem checkVerticalCellLabels_sound (data : BoundaryValueData) (cell : VerticalCellLevels)
    (value : Nat → ℝ) (correct : data.Correct value)
    (checked : checkVerticalCellLabels data cell = true)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (continuous : ContinuousOn f (Icc a b))
    (lower : f a = value cell.lower) (upper : f b = value cell.upper)
    (monotone : match cell.orientation with
      | .increasing => StrictMonoOn f (Icc a b)
      | .decreasing => StrictAntiOn f (Icc a b)) :
    (∃! y : ℝ, y ∈ Ioo a b ∧ f y = value cell.level) ↔ verticalCellCrosses data cell = true := by
  cases hlo : data.comparisons.toList[cell.lowerTest]? with
  | none => simp [checkVerticalCellLabels, hlo] at checked
  | some lo =>
    cases hhi : data.comparisons.toList[cell.upperTest]? with
    | none => simp [checkVerticalCellLabels, hlo, hhi] at checked
    | some hi =>
      have href : lo.lhs = cell.lower ∧ lo.rhs = cell.level ∧
          hi.lhs = cell.upper ∧ hi.rhs = cell.level := by
        simpa [checkVerticalCellLabels, hlo, hhi] using checked
      have hloSign := correct lo (List.mem_of_getElem? hlo)
      have hhiSign := correct hi (List.mem_of_getElem? hhi)
      rw [href.1, href.2.1, ← lower] at hloSign
      rw [href.2.2.1, href.2.2.2, ← upper] at hhiSign
      cases hdir : cell.orientation with
      | increasing =>
        rw [verticalLevel_iff_increasing hab continuous (by simpa [hdir] using monotone)]
        simp only [verticalCellCrosses, hlo, hhi, hdir, decide_eq_true_eq,
          ordered_lt_iff hloSign, ordered_gt_iff hhiSign]
      | decreasing =>
        rw [verticalLevel_iff_decreasing hab continuous (by simpa [hdir] using monotone)]
        simp only [verticalCellCrosses, hlo, hhi, hdir, decide_eq_true_eq,
          ordered_gt_iff hloSign, ordered_lt_iff hhiSign, and_comm]

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.checkVerticalCellLabels_sound

