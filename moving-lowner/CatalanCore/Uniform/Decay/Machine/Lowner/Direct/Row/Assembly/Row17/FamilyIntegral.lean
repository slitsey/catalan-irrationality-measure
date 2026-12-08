module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row17.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row17Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row17Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row17Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ResidualTransport
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



#time theorem family_integral_checked : RowPeriod.actualResidualTest KernelCache.certifiedFactory
    (RowPeriod.residualFromPieces ResidualKernel.packedResidualKernel.check) data
    (RowPeriod.imageLo data period_dimension .wide) (RowPeriod.imageHi data period_dimension .wide)
    data.period.familyIntegral=true :=
  residualTest_of_literals data Lowner.Banded.Root.Row17.geometry RowChecks.Row17.geometry_matched
    Lowner.Banded.Root.Row17.values.J (HEq.refl _)
    _ _ Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi
    (heq_of_eq wide_imageLo) (heq_of_eq wide_imageHi) _
    period_wide_algebra_checked period_selection_checked
    PeriodChecks.Row17Family.checked


#print axioms family_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
