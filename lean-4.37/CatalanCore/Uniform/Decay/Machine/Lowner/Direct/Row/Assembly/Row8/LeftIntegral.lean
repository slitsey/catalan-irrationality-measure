module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row8.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row8Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row8Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row8Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.IntegralTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8EndParts.LeftSelectionChecked
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row8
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
    Lowner.Banded.Root.Row8.geometry (RowChecks.Row8.geometry_matched a ha hb) Lowner.Banded.Root.Row8.values.J (HEq.refl _)
    _ _ (PeriodLiterals.restoredLo RowCases.Row8Ends.period false)
    (PeriodLiterals.restoredHi RowCases.Row8Ends.period false) (HEq.refl _) (HEq.refl _)
    _ _ (RowChecks.Row8Ends.left_algebra_checked a ha hb) (RowChecks.Row8Ends.left_selection_checked a ha hb)
    PeriodChecks.Row8Left.checked


#print axioms left_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row8
