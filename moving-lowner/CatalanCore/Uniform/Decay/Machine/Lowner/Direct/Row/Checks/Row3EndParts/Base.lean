module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.DependentReceipt
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row3Parts.PeriodSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row3Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row3Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
noncomputable abbrev data := RowCases.Row3Ends.row s hs (HelperTables.Row3.helperSlots_for_parameter s hs)
#time theorem dimension : (data s hs).period.dimension=(data s hs).format.dimension := rfl
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row3Ends
