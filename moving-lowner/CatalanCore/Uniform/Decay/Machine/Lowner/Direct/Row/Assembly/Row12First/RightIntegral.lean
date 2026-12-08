module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstEndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row12FirstLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row12FirstRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row12FirstFamily
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem right_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow (data a ha hb ) (period_dimension a ha hb ) true)
    (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .right) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .right)
    (data a ha hb ).period.rightIntegral (data a ha hb ).period.algebra.rightValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow (data a ha hb ) (period_dimension a ha hb ) true)
    Lowner.Banded.Root.Row12First.geometry (RowChecks.Row12First.geometry_matched a ha hb ) Lowner.Banded.Root.Row12First.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row12FirstEnds.period true)
    (PeriodLiterals.restoredHi RowCases.Row12FirstEnds.period true) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row12FirstEnds.right_algebra_checked a ha hb ) (RowChecks.Row12FirstEnds.right_selection_checked a ha hb )
    PeriodChecks.Row12FirstRight.checked


#print axioms right_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
