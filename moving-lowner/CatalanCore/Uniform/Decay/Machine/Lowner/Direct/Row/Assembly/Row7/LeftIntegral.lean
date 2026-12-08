module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row7.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row7EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row7Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row7Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row7Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row7EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7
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
    Lowner.Banded.Root.Row7.geometry (RowChecks.Row7.geometry_matched s hs) Lowner.Banded.Root.Row7.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row7Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row7Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row7Ends.left_algebra_checked s hs) (RowChecks.Row7Ends.left_selection_checked s hs)
    PeriodChecks.Row7Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7
