module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerEndParts.RightAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerEnds
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem right_selection_literal : finiteLeafCheck Lowner.Banded.Root.Row13Inner.geometry (.reW (.param 2)) (RowPeriod.imageLo (data a ha hb ) (dimension a ha hb ) .right) (RowPeriod.imageHi (data a ha hb ) (dimension a ha hb ) .right)=true := by
  change finiteLeafCheck Lowner.Banded.Root.Row13Inner.geometry (.reW (.param 2)) (RowChecks.Row13Inner.periodLiteralLo .right) (RowChecks.Row13Inner.periodLiteralHi .right)=true
  decide +kernel
#print axioms right_selection_literal
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerEnds
