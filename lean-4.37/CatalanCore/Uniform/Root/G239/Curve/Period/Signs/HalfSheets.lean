module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CheckedRoot
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfUnitCheck
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfBulkChecks
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set Arithmetic Unit

theorem half_left_zero_sheet_bound : ∀ s∈Icc (0 : ℝ) 1,
    ‖(familyPrepared nodeParameterInnerLeft).y 0 (highPath s)-seedTime unitScale HalfLeftZero.approximation s‖≤1/20000000000 := by
  exact checked_family_sheet nodeParameterInnerLeft (nodeListDelta/2) HalfLeftZero.coordinates (-1)
    (by simpa only [Int.cast_neg,Int.cast_one] using nodeParameterInnerLeft_val)
    (by norm_num [HalfLeftZero.coordinates,nodeListCentre,nodeListDelta])
    candidateHalfLeft_checked HalfLeftZero.approximation HalfLeftZero.inverse rfl rfl halfLeftZero_checked
    false anchor_halfLeftZero_checked
#print axioms half_left_zero_sheet_bound

theorem half_left_two_sheet_bound : ∀ s∈Icc (0 : ℝ) 1,
    ‖(familyPrepared nodeParameterInnerLeft).y 2 (highPath s)-seedTime unitScale HalfLeftTwo.approximation s‖≤1/20000000000 := by
  exact checked_family_sheet nodeParameterInnerLeft (nodeListDelta/2) HalfLeftTwo.coordinates (-1)
    (by simpa only [Int.cast_neg,Int.cast_one] using nodeParameterInnerLeft_val)
    (by norm_num [HalfLeftTwo.coordinates,nodeListCentre,nodeListDelta])
    candidateHalfLeft_checked HalfLeftTwo.approximation HalfLeftTwo.inverse rfl rfl halfLeftTwo_checked
    true anchor_halfLeftTwo_checked
#print axioms half_left_two_sheet_bound

theorem half_right_zero_sheet_bound : ∀ s∈Icc (0 : ℝ) 1,
    ‖(familyPrepared nodeParameterInnerRight).y 0 (highPath s)-seedTime unitScale HalfRightZero.approximation s‖≤1/20000000000 := by
  exact checked_family_sheet nodeParameterInnerRight (nodeListDelta/2) HalfRightZero.coordinates 1
    (by simpa only [Int.cast_neg,Int.cast_one] using nodeParameterInnerRight_val)
    (by norm_num [HalfRightZero.coordinates,nodeListCentre,nodeListDelta])
    candidateHalfRight_checked HalfRightZero.approximation HalfRightZero.inverse rfl rfl halfRightZero_checked
    false anchor_halfRightZero_checked
#print axioms half_right_zero_sheet_bound

theorem half_right_two_sheet_bound : ∀ s∈Icc (0 : ℝ) 1,
    ‖(familyPrepared nodeParameterInnerRight).y 2 (highPath s)-seedTime unitScale HalfRightTwo.approximation s‖≤1/20000000000 := by
  exact checked_family_sheet nodeParameterInnerRight (nodeListDelta/2) HalfRightTwo.coordinates 1
    (by simpa only [Int.cast_neg,Int.cast_one] using nodeParameterInnerRight_val)
    (by norm_num [HalfRightTwo.coordinates,nodeListCentre,nodeListDelta])
    candidateHalfRight_checked HalfRightTwo.approximation HalfRightTwo.inverse rfl rfl halfRightTwo_checked
    true anchor_halfRightTwo_checked
#print axioms half_right_two_sheet_bound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
