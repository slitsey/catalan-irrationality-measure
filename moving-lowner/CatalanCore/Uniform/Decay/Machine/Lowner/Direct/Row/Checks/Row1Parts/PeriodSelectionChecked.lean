module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.PeriodWideAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_selection_checked : finiteLeafCheck data.format.geometry (.reW data.format.values.J)
    (RowPeriod.imageLo data period_dimension .wide) (RowPeriod.imageHi data period_dimension .wide)=true := by decide +kernel
#print axioms period_selection_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
