module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Parts.PeriodWideAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_selection_literal : finiteLeafCheck Lowner.Banded.Root.Row17.geometry (.reW (.param 1)) (RowPeriod.imageLo data period_dimension .wide) (RowPeriod.imageHi data period_dimension .wide)=true := by
  change finiteLeafCheck Lowner.Banded.Root.Row17.geometry (.reW (.param 1)) (periodLiteralLo .wide) (periodLiteralHi .wide)=true
  decide +kernel
#print axioms period_selection_literal
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17
