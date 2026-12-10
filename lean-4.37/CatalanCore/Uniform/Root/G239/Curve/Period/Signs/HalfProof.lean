module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.PeriodEstimate
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfSheets
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Arithmetic Unit PeriodContinuity

theorem inner_signs : (familyPrepared nodeParameterInnerLeft).period<0 ∧
    0<(familyPrepared nodeParameterInnerRight).period := by
  constructor
  · exact period_sign_of_checks (familyPrepared nodeParameterInnerLeft)
      (by rw [familyPrepared_ends]; exact familyEnds_left_row_point _)
      (by rw [familyPrepared_ends]; exact familyEnds_right_row_point _)
      HalfLeftZero.approximation HalfLeftTwo.approximation rfl rfl (by decide) (by decide)
      false 7 1000000000 integralHalfLeft_checked (by norm_num) half_left_zero_sheet_bound half_left_two_sheet_bound
  · exact period_sign_of_checks (familyPrepared nodeParameterInnerRight)
      (by rw [familyPrepared_ends]; exact familyEnds_left_row_point _)
      (by rw [familyPrepared_ends]; exact familyEnds_right_row_point _)
      HalfRightZero.approximation HalfRightTwo.approximation rfl rfl (by decide) (by decide)
      true 7 1000000000 integralHalfRight_checked (by norm_num) half_right_zero_sheet_bound half_right_two_sheet_bound
#print axioms inner_signs
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
