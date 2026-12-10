module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row3Parts.PeriodCoverChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row3
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
#time theorem period_wide_family_checked : Lowner.Banded.Root.Row3.family.algebraCheck (RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide)=true := by
  change Lowner.Banded.Root.Row3.family.algebraCheck (periodLiteralLo .wide) (periodLiteralHi .wide)=true
  decide +kernel
#print axioms period_wide_family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row3
