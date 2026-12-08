module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row13Inner.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerEndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row13InnerLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row13InnerRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row13InnerFamily
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerEndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem left_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow (data a ha hb ) (period_dimension a ha hb ) false)
    (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .left) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .left)
    (data a ha hb ).period.leftIntegral (data a ha hb ).period.algebra.leftValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow (data a ha hb ) (period_dimension a ha hb ) false)
    Lowner.Banded.Root.Row13Inner.geometry (RowChecks.Row13Inner.geometry_matched a ha hb ) Lowner.Banded.Root.Row13Inner.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row13InnerEnds.period false)
    (PeriodLiterals.restoredHi RowCases.Row13InnerEnds.period false) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row13InnerEnds.left_algebra_checked a ha hb ) (RowChecks.Row13InnerEnds.left_selection_checked a ha hb )
    PeriodChecks.Row13InnerLeft.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
