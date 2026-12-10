module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.PeriodEstimate
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.EndpointSheets
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralLeftCheck
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralRightCheck
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Arithmetic Unit PeriodContinuity

theorem endpoint_signs : (familyPrepared nodeParameterLeft).period<0 ∧
    0<(familyPrepared nodeParameterRight).period := by
  constructor
  · exact period_sign_of_checks (familyPrepared nodeParameterLeft)
      (by rw [familyPrepared_ends]; exact familyEnds_left_row_point _)
      (by rw [familyPrepared_ends]; exact familyEnds_right_row_point _)
      LeftZero.approximation LeftTwo.approximation rfl rfl (by decide) (by decide)
      false 3 200000000 integralLeft_checked (by norm_num) left_zero_sheet_bound left_two_sheet_bound
  · exact period_sign_of_checks (familyPrepared nodeParameterRight)
      (by rw [familyPrepared_ends]; exact familyEnds_left_row_point _)
      (by rw [familyPrepared_ends]; exact familyEnds_right_row_point _)
      unitApproximation RightTwo.approximation rfl rfl (by decide) (by decide)
      true 3 200000000 integralRight_checked (by norm_num) right_zero_sheet_bound right_two_sheet_bound
#print axioms endpoint_signs
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
