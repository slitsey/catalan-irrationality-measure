module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CheckedRoot
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.UnitChecks
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.BulkChecks
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CandidateLeftCheck
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CandidateRightCheck
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.AnchorUnitCheck
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.AnchorBulkChecks
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set Arithmetic Unit

 theorem left_zero_sheet_bound : ∀ s∈Icc (0 : ℝ) 1,
    ‖(familyPrepared nodeParameterLeft).y 0 (highPath s)-seedTime unitScale LeftZero.approximation s‖≤1/20000000000 := by
  exact checked_family_sheet nodeParameterLeft nodeListDelta LeftZero.coordinates (-1)
    (by simpa only [Int.cast_neg,Int.cast_one] using parameter_left_eq)
    (by norm_num [LeftZero.coordinates,nodeListCentre,nodeListDelta])
    candidateLeft_checked LeftZero.approximation LeftZero.inverse rfl rfl leftZero_checked
    false anchor_leftZero_checked
#print axioms left_zero_sheet_bound

 theorem left_two_sheet_bound : ∀ s∈Icc (0 : ℝ) 1,
    ‖(familyPrepared nodeParameterLeft).y 2 (highPath s)-seedTime unitScale LeftTwo.approximation s‖≤1/20000000000 := by
  exact checked_family_sheet nodeParameterLeft nodeListDelta LeftTwo.coordinates (-1)
    (by simpa only [Int.cast_neg,Int.cast_one] using parameter_left_eq)
    (by norm_num [LeftTwo.coordinates,nodeListCentre,nodeListDelta])
    candidateLeft_checked LeftTwo.approximation LeftTwo.inverse rfl rfl leftTwo_checked
    true anchor_leftTwo_checked
#print axioms left_two_sheet_bound

 theorem right_zero_sheet_bound : ∀ s∈Icc (0 : ℝ) 1,
    ‖(familyPrepared nodeParameterRight).y 0 (highPath s)-seedTime unitScale unitApproximation s‖≤1/20000000000 := by
  exact checked_family_sheet nodeParameterRight nodeListDelta unitCoordinates 1
    (by simpa only [Int.cast_neg,Int.cast_one] using parameter_right_eq)
    (by norm_num [unitCoordinates,nodeListCentre,nodeListDelta])
    candidateRight_checked unitApproximation unitInverse rfl rfl periodRootUnit_checked
    false anchor_unit_checked
#print axioms right_zero_sheet_bound

 theorem right_two_sheet_bound : ∀ s∈Icc (0 : ℝ) 1,
    ‖(familyPrepared nodeParameterRight).y 2 (highPath s)-seedTime unitScale RightTwo.approximation s‖≤1/20000000000 := by
  exact checked_family_sheet nodeParameterRight nodeListDelta RightTwo.coordinates 1
    (by simpa only [Int.cast_neg,Int.cast_one] using parameter_right_eq)
    (by norm_num [RightTwo.coordinates,nodeListCentre,nodeListDelta])
    candidateRight_checked RightTwo.approximation RightTwo.inverse rfl rfl rightTwo_checked
    true anchor_rightTwo_checked
#print axioms right_two_sheet_bound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
