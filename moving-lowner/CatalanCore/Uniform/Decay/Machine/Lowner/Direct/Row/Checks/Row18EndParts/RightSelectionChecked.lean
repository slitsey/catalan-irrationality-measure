module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row18EndParts.RightSelectionLiteral
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem right_selection_checked : finiteLeafCheck data.format.geometry (.reW data.format.values.J) (RowPeriod.imageLo data dimension .right) (RowPeriod.imageHi data dimension .right)=true :=
  finiteLeafCheck_of_geometry RowChecks.Row18.geometry_matched _ _ (HEq.refl _) _ _ _ _
    (HEq.refl _) (HEq.refl _) right_selection_literal
#print axioms right_selection_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18Ends
