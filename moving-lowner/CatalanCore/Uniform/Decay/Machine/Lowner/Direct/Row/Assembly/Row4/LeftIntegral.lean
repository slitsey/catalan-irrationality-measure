module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row4.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row4Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row4Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row4Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row4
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
    Lowner.Banded.Root.Row4.geometry (RowChecks.Row4.geometry_matched s hs) Lowner.Banded.Root.Row4.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row4Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row4Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row4Ends.left_algebra_checked s hs) (RowChecks.Row4Ends.left_selection_checked s hs)
    PeriodChecks.Row4Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row4
