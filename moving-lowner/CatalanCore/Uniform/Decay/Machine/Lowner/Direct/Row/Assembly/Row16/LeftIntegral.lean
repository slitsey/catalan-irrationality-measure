module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row16.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row16EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row16Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row16Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row16Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row16EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row16
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



#time theorem left_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow data period_dimension false)
    (RowPeriod.imageLo data period_dimension .left) (RowPeriod.imageHi data period_dimension .left)
    data.period.leftIntegral data.period.algebra.leftValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow data period_dimension false)
    Lowner.Banded.Root.Row16.geometry RowChecks.Row16.geometry_matched Lowner.Banded.Root.Row16.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row16Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row16Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ RowChecks.Row16Ends.left_algebra_checked RowChecks.Row16Ends.left_selection_checked
    PeriodChecks.Row16Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row16
