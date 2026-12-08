module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4EndParts.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
#time theorem left_family_checked : Lowner.Banded.Root.Row4.family.algebraCheck (RowPeriod.imageLo (data s hs) (dimension s hs) .left) (RowPeriod.imageHi (data s hs) (dimension s hs) .left)=true := by
  change Lowner.Banded.Root.Row4.family.algebraCheck (RowChecks.Row4.periodLiteralLo .left) (RowChecks.Row4.periodLiteralHi .left)=true
  decide +kernel
#print axioms left_family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4Ends
