module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19EndParts.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem left_family_checked : Lowner.Banded.Root.Row19.family.algebraCheck (RowPeriod.imageLo data dimension .left) (RowPeriod.imageHi data dimension .left)=true := by
  change Lowner.Banded.Root.Row19.family.algebraCheck (RowChecks.Row19.periodLiteralLo .left) (RowChecks.Row19.periodLiteralHi .left)=true
  decide +kernel
#print axioms left_family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Ends
