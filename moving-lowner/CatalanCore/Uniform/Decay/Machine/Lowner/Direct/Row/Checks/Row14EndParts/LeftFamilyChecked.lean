module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14EndParts.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
#time theorem left_family_checked : Lowner.Banded.Root.Row14.family.algebraCheck (RowPeriod.imageLo (data s hs) (dimension s hs) .left) (RowPeriod.imageHi (data s hs) (dimension s hs) .left)=true := by
  change Lowner.Banded.Root.Row14.family.algebraCheck (RowChecks.Row14.periodLiteralLo .left) (RowChecks.Row14.periodLiteralHi .left)=true
  decide +kernel
#print axioms left_family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Ends
