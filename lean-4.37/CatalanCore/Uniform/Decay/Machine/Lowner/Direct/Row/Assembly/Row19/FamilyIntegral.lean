module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row19.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row19Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row19Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row19Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ResidualTransport
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



#time theorem family_integral_checked : RowPeriod.actualResidualTest KernelCache.certifiedFactory
    (RowPeriod.residualFromPieces ResidualKernel.packedResidualKernel.check) data
    (RowPeriod.imageLo data period_dimension .wide) (RowPeriod.imageHi data period_dimension .wide)
    data.period.familyIntegral=true :=
  residualTest_of_literals data Lowner.Banded.Root.Row19.geometry RowChecks.Row19.geometry_matched
    Lowner.Banded.Root.Row19.values.J (HEq.refl _)
    _ _ Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi
    (heq_of_eq wide_imageLo) (heq_of_eq wide_imageHi) _
    period_wide_algebra_checked period_selection_checked
    PeriodChecks.Row19Family.checked


#print axioms family_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
