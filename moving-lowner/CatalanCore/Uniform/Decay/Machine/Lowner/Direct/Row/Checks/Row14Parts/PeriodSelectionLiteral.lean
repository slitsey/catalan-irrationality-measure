module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Parts.PeriodWideAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
#time theorem period_selection_literal : finiteLeafCheck Lowner.Banded.Root.Row14.geometry (.reW (.param 2)) (RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide)=true := by
  change finiteLeafCheck Lowner.Banded.Root.Row14.geometry (.reW (.param 2)) (periodLiteralLo .wide) (periodLiteralHi .wide)=true
  decide +kernel
#print axioms period_selection_literal
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
