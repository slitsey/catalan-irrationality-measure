module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row6.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row6EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row6Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row6Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row6Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row6EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row6
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

#time theorem left_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow (data s hs) (period_dimension s hs) false)
    (RowPeriod.imageLo (data s hs) (period_dimension s hs) .left) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .left)
    (data s hs).period.leftIntegral (data s hs).period.algebra.leftValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow (data s hs) (period_dimension s hs) false)
    Lowner.Banded.Root.Row6.geometry (RowChecks.Row6.geometry_matched s hs) Lowner.Banded.Root.Row6.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row6Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row6Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row6Ends.left_algebra_checked s hs) (RowChecks.Row6Ends.left_selection_checked s hs)
    PeriodChecks.Row6Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row6
