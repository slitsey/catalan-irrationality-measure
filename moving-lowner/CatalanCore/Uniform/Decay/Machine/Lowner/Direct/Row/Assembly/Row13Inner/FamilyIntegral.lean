module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row13Inner.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerEndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row13InnerLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row13InnerRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row13InnerFamily
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ResidualTransport
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem family_integral_checked : RowPeriod.actualResidualTest KernelCache.certifiedFactory
    (RowPeriod.residualFromPieces ResidualKernel.packedResidualKernel.check) (data a ha hb )
    (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide)
    (data a ha hb ).period.familyIntegral=true :=
  residualTest_of_literals (data a ha hb ) Lowner.Banded.Root.Row13Inner.geometry (RowChecks.Row13Inner.geometry_matched a ha hb )
    Lowner.Banded.Root.Row13Inner.values.J (HEq.refl _)
    _ _ Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi
    (heq_of_eq (wide_imageLo a ha hb )) (heq_of_eq (wide_imageHi a ha hb )) _
    (period_wide_algebra_checked a ha hb ) (period_selection_checked a ha hb )
    PeriodChecks.Row13InnerFamily.checked


#print axioms family_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
