module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstParts.PeriodCoverChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12First
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem period_wide_family_checked : Lowner.Banded.Root.Row12First.family.algebraCheck (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide)=true := by
  change Lowner.Banded.Root.Row12First.family.algebraCheck (periodLiteralLo .wide) (periodLiteralHi .wide)=true
  decide +kernel
#print axioms period_wide_family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12First
