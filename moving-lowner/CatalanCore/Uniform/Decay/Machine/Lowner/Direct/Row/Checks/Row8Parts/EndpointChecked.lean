module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.ProgramChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Helpers.Row8
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option profiler true
#time theorem endpoint_checked (a : ℕ) (ha : 1≤a) (hb : a≤4) :
    EndpointSyntax.check (data a ha hb).format (data a ha hb).program (data a ha hb).endpoint=true := by
  interval_cases a
  · exact List.all_eq_true.mp HelperChecks.Row8.endpoint_layout_checked (0 : Fin 4) (List.mem_finRange _)
  · exact List.all_eq_true.mp HelperChecks.Row8.endpoint_layout_checked (1 : Fin 4) (List.mem_finRange _)
  · exact List.all_eq_true.mp HelperChecks.Row8.endpoint_layout_checked (2 : Fin 4) (List.mem_finRange _)
  · exact List.all_eq_true.mp HelperChecks.Row8.endpoint_layout_checked (3 : Fin 4) (List.mem_finRange _)
#print axioms endpoint_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
