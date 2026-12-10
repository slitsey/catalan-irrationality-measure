module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row17.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row17Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row17Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row17Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



#time theorem left_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow data period_dimension false)
    (RowPeriod.imageLo data period_dimension .left) (RowPeriod.imageHi data period_dimension .left)
    data.period.leftIntegral data.period.algebra.leftValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow data period_dimension false)
    Lowner.Banded.Root.Row17.geometry RowChecks.Row17.geometry_matched Lowner.Banded.Root.Row17.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row17Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row17Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ RowChecks.Row17Ends.left_algebra_checked RowChecks.Row17Ends.left_selection_checked
    PeriodChecks.Row17Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
