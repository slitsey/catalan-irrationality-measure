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

#time theorem left_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow data period_dimension false)
    (RowPeriod.imageLo data period_dimension .left) (RowPeriod.imageHi data period_dimension .left)
    data.period.leftIntegral data.period.algebra.leftValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow data period_dimension false)
    Lowner.Banded.Root.Row1.geometry RowChecks.Row1.geometry_matched Lowner.Banded.Root.Row1.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row1Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row1Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ RowChecks.Row1Ends.left_algebra_checked RowChecks.Row1Ends.left_selection_checked
    PeriodChecks.Row1Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
