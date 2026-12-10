module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row6EndParts.LeftAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row6Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
#time theorem left_selection_literal : finiteLeafCheck Lowner.Banded.Root.Row6.geometry (.reW (.param 2)) (RowPeriod.imageLo (data s hs) (dimension s hs) .left) (RowPeriod.imageHi (data s hs) (dimension s hs) .left)=true := by
  change finiteLeafCheck Lowner.Banded.Root.Row6.geometry (.reW (.param 2)) (RowChecks.Row6.periodLiteralLo .left) (RowChecks.Row6.periodLiteralHi .left)=true
  decide +kernel
#print axioms left_selection_literal
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row6Ends
