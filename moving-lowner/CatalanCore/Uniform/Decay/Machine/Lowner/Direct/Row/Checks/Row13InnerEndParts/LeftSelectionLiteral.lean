module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerEndParts.LeftAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerEnds
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem left_selection_literal : finiteLeafCheck Lowner.Banded.Root.Row13Inner.geometry (.reW (.param 2)) (RowPeriod.imageLo (data a ha hb ) (dimension a ha hb ) .left) (RowPeriod.imageHi (data a ha hb ) (dimension a ha hb ) .left)=true := by
  change finiteLeafCheck Lowner.Banded.Root.Row13Inner.geometry (.reW (.param 2)) (RowChecks.Row13Inner.periodLiteralLo .left) (RowChecks.Row13Inner.periodLiteralHi .left)=true
  decide +kernel
#print axioms left_selection_literal
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerEnds
