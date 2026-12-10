module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.ProgramChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Helpers.Row13Inner
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem endpoint_checked : EndpointSyntax.check (data a ha hb ).format (data a ha hb ).program (data a ha hb ).endpoint=true := by
  interval_cases a
  · exact List.all_eq_true.mp HelperChecks.Row13Inner.endpoint_layout_checked (0 : Fin 4) (List.mem_finRange _)
  · exact List.all_eq_true.mp HelperChecks.Row13Inner.endpoint_layout_checked (1 : Fin 4) (List.mem_finRange _)
  · exact List.all_eq_true.mp HelperChecks.Row13Inner.endpoint_layout_checked (2 : Fin 4) (List.mem_finRange _)
  · exact List.all_eq_true.mp HelperChecks.Row13Inner.endpoint_layout_checked (3 : Fin 4) (List.mem_finRange _)
#print axioms endpoint_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
