module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row19.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row19Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row19Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row19Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



#time theorem left_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow data period_dimension false)
    (RowPeriod.imageLo data period_dimension .left) (RowPeriod.imageHi data period_dimension .left)
    data.period.leftIntegral data.period.algebra.leftValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow data period_dimension false)
    Lowner.Banded.Root.Row19.geometry RowChecks.Row19.geometry_matched Lowner.Banded.Root.Row19.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row19Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row19Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ RowChecks.Row19Ends.left_algebra_checked RowChecks.Row19Ends.left_selection_checked
    PeriodChecks.Row19Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
