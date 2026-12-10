module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row10.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row10Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row10Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row10Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem right_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow (data a ha hb) (period_dimension a ha hb) true)
    (RowPeriod.imageLo (data a ha hb) (period_dimension a ha hb) .right) (RowPeriod.imageHi (data a ha hb) (period_dimension a ha hb) .right)
    (data a ha hb).period.rightIntegral (data a ha hb).period.algebra.rightValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow (data a ha hb) (period_dimension a ha hb) true)
    Lowner.Banded.Root.Row10.geometry (RowChecks.Row10.geometry_matched a ha hb) Lowner.Banded.Root.Row10.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row10Ends.period true)
    (PeriodLiterals.restoredHi RowCases.Row10Ends.period true) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row10Ends.right_algebra_checked a ha hb) (RowChecks.Row10Ends.right_selection_checked a ha hb)
    PeriodChecks.Row10Right.checked


#print axioms right_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
