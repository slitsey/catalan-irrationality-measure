module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstEndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row12FirstLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row12FirstRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row12FirstFamily
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ResidualTransport
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem family_integral_checked : RowPeriod.actualResidualTest KernelCache.certifiedFactory
    (RowPeriod.residualFromPieces ResidualKernel.packedResidualKernel.check) (data a ha hb )
    (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide)
    (data a ha hb ).period.familyIntegral=true :=
  residualTest_of_literals (data a ha hb ) Lowner.Banded.Root.Row12First.geometry (RowChecks.Row12First.geometry_matched a ha hb )
    Lowner.Banded.Root.Row12First.values.J (HEq.refl _)
    _ _ Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi
    (heq_of_eq (wide_imageLo a ha hb )) (heq_of_eq (wide_imageHi a ha hb )) _
    (period_wide_algebra_checked a ha hb ) (period_selection_checked a ha hb )
    PeriodChecks.Row12FirstFamily.checked


#print axioms family_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
