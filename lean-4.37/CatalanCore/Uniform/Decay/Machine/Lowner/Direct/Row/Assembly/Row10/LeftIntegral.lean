module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row10.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row10Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row10Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row10Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem left_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow (data a ha hb) (period_dimension a ha hb) false)
    (RowPeriod.imageLo (data a ha hb) (period_dimension a ha hb) .left) (RowPeriod.imageHi (data a ha hb) (period_dimension a ha hb) .left)
    (data a ha hb).period.leftIntegral (data a ha hb).period.algebra.leftValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow (data a ha hb) (period_dimension a ha hb) false)
    Lowner.Banded.Root.Row10.geometry (RowChecks.Row10.geometry_matched a ha hb) Lowner.Banded.Root.Row10.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row10Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row10Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row10Ends.left_algebra_checked a ha hb) (RowChecks.Row10Ends.left_selection_checked a ha hb)
    PeriodChecks.Row10Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
