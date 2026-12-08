module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row16EndParts.LeftAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem left_selection_literal : finiteLeafCheck Lowner.Banded.Root.Row16.geometry (.reW (.param 1)) (RowPeriod.imageLo data dimension .left) (RowPeriod.imageHi data dimension .left)=true := by
  change finiteLeafCheck Lowner.Banded.Root.Row16.geometry (.reW (.param 1)) (RowChecks.Row16.periodLiteralLo .left) (RowChecks.Row16.periodLiteralHi .left)=true
  decide +kernel
#print axioms left_selection_literal
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16Ends
