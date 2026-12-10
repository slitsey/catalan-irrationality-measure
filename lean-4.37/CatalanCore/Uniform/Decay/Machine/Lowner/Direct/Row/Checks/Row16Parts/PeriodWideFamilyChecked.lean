module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row16Parts.PeriodCoverChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_wide_family_checked : Lowner.Banded.Root.Row16.family.algebraCheck (RowPeriod.imageLo data period_dimension .wide) (RowPeriod.imageHi data period_dimension .wide)=true := by
  change Lowner.Banded.Root.Row16.family.algebraCheck (periodLiteralLo .wide) (periodLiteralHi .wide)=true
  decide +kernel
#print axioms period_wide_family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16
