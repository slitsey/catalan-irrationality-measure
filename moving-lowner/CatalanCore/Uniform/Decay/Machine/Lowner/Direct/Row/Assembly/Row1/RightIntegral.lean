module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row1.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row1Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row1Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row1Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

#time theorem right_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow data period_dimension true)
    (RowPeriod.imageLo data period_dimension .right) (RowPeriod.imageHi data period_dimension .right)
    data.period.rightIntegral data.period.algebra.rightValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow data period_dimension true)
    Lowner.Banded.Root.Row1.geometry RowChecks.Row1.geometry_matched Lowner.Banded.Root.Row1.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row1Ends.period true)
    (PeriodLiterals.restoredHi RowCases.Row1Ends.period true) (HEq.refl _) (HEq.refl _)
    _ _ RowChecks.Row1Ends.right_algebra_checked RowChecks.Row1Ends.right_selection_checked
    PeriodChecks.Row1Right.checked


#print axioms right_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
