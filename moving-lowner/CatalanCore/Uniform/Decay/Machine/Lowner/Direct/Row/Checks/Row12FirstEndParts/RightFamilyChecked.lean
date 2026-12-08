module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstEndParts.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12FirstEnds
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem right_family_checked : Lowner.Banded.Root.Row12First.family.algebraCheck (RowPeriod.imageLo (data a ha hb ) (dimension a ha hb ) .right) (RowPeriod.imageHi (data a ha hb ) (dimension a ha hb ) .right)=true := by
  change Lowner.Banded.Root.Row12First.family.algebraCheck (RowChecks.Row12First.periodLiteralLo .right) (RowChecks.Row12First.periodLiteralHi .right)=true
  decide +kernel
#print axioms right_family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12FirstEnds
