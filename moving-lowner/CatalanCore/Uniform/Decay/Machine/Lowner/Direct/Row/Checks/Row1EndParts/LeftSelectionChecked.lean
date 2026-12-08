module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1EndParts.LeftSelectionLiteral
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem left_selection_checked : finiteLeafCheck data.format.geometry (.reW data.format.values.J) (RowPeriod.imageLo data dimension .left) (RowPeriod.imageHi data dimension .left)=true :=
  finiteLeafCheck_of_geometry RowChecks.Row1.geometry_matched _ _ (HEq.refl _) _ _ _ _
    (HEq.refl _) (HEq.refl _) left_selection_literal
#print axioms left_selection_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1Ends
