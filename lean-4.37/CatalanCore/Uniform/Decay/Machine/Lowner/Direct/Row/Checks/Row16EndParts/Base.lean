module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.DependentReceipt
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row16Parts.PeriodSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row16Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
noncomputable abbrev data := RowCases.Row16Ends.row  (HelperTables.Row16.helperSlots_checked)
#time theorem dimension : data.period.dimension=data.format.dimension := rfl
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16Ends
