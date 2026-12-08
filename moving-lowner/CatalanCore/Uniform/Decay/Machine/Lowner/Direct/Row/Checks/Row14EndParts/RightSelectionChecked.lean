module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14EndParts.RightSelectionLiteral
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
#time theorem right_selection_checked : finiteLeafCheck (data s hs).format.geometry (.reW (data s hs).format.values.J) (RowPeriod.imageLo (data s hs) (dimension s hs) .right) (RowPeriod.imageHi (data s hs) (dimension s hs) .right)=true :=
  finiteLeafCheck_of_geometry (RowChecks.Row14.geometry_matched s hs) _ _ (HEq.refl _) _ _ _ _
    (HEq.refl _) (HEq.refl _) (right_selection_literal s hs)
#print axioms right_selection_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Ends
