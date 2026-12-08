module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.DependentReceipt
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.PeriodSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13InnerEnds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerEnds
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
noncomputable abbrev data := RowCases.Row13InnerEnds.row a ha hb (HelperTables.Row13Inner.helperSlots_for_parameter a ha hb)
#time theorem dimension : (data a ha hb ).period.dimension=(data a ha hb ).format.dimension := rfl
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerEnds
