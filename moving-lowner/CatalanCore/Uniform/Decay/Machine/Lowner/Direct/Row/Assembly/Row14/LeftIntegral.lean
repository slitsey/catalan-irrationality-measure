module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row14.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row14Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row14Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row14Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)

#time theorem left_integral_checked : RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest
    (RowPeriod.endpointRow (data s hs) (period_dimension s hs) false)
    (RowPeriod.imageLo (data s hs) (period_dimension s hs) .left) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .left)
    (data s hs).period.leftIntegral (data s hs).period.algebra.leftValue=true :=
  integralTest_of_literals (RowPeriod.endpointRow (data s hs) (period_dimension s hs) false)
    Lowner.Banded.Root.Row14.geometry (RowChecks.Row14.geometry_matched s hs) Lowner.Banded.Root.Row14.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row14Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row14Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row14Ends.left_algebra_checked s hs) (RowChecks.Row14Ends.left_selection_checked s hs)
    PeriodChecks.Row14Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
