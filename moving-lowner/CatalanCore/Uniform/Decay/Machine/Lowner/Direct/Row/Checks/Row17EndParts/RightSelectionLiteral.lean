module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17EndParts.RightAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem right_selection_literal : finiteLeafCheck Lowner.Banded.Root.Row17.geometry (.reW (.param 1)) (RowPeriod.imageLo data dimension .right) (RowPeriod.imageHi data dimension .right)=true := by
  change finiteLeafCheck Lowner.Banded.Root.Row17.geometry (.reW (.param 1)) (RowChecks.Row17.periodLiteralLo .right) (RowChecks.Row17.periodLiteralHi .right)=true
  decide +kernel
#print axioms right_selection_literal
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17Ends
