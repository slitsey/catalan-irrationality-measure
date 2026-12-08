module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Parts.ProgramChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Helpers.Row17
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time theorem endpoint_checked : EndpointSyntax.check data.format data.program data.endpoint=true := by
  exact List.all_eq_true.mp HelperChecks.Row17.endpoint_layout_checked (0 : Fin 1) (List.mem_finRange _)
#print axioms endpoint_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17
