module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row6.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row6EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row6Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row6Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row6Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row6
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

#time theorem right_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow (data s hs) (period_dimension s hs) true)
    (RowPeriod.imageLo (data s hs) (period_dimension s hs) .right) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .right)
    (data s hs).period.rightIntegral (data s hs).period.algebra.rightValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow (data s hs) (period_dimension s hs) true)
    Lowner.Banded.Root.Row6.geometry (RowChecks.Row6.geometry_matched s hs) Lowner.Banded.Root.Row6.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row6Ends.period true)
    (PeriodLiterals.restoredHi RowCases.Row6Ends.period true) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row6Ends.right_algebra_checked s hs) (RowChecks.Row6Ends.right_selection_checked s hs)
    PeriodChecks.Row6Right.checked


#print axioms right_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row6
