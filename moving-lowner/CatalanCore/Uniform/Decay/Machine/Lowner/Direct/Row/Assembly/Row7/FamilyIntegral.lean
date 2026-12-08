module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row7.WideBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.FactorTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndGeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row7EndParts.RightSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row7Left
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row7Right
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Row7Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ResidualTransport
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

#time theorem family_integral_checked : RowPeriod.actualResidualTest KernelCache.certifiedFactory
    (RowPeriod.residualFromPieces ResidualKernel.packedResidualKernel.check) (data s hs)
    (RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide)
    (data s hs).period.familyIntegral=true :=
  residualTest_of_literals (data s hs) Lowner.Banded.Root.Row7.geometry (RowChecks.Row7.geometry_matched s hs)
    Lowner.Banded.Root.Row7.values.J (HEq.refl _)
    _ _ Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi
    (heq_of_eq (wide_imageLo s hs)) (heq_of_eq (wide_imageHi s hs)) _
    (period_wide_algebra_checked s hs) (period_selection_checked s hs)
    PeriodChecks.Row7Family.checked


#print axioms family_integral_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7
