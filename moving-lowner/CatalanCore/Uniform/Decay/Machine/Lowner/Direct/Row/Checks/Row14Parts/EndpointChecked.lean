module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Parts.ProgramChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Helpers.Row14
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
#time theorem endpoint_checked : EndpointSyntax.check (data s hs).format (data s hs).program (data s hs).endpoint=true := by
  rcases hs with rfl | rfl
  · exact List.all_eq_true.mp HelperChecks.Row14.endpoint_layout_checked (0 : Fin 2) (List.mem_finRange _)
  · exact List.all_eq_true.mp HelperChecks.Row14.endpoint_layout_checked (1 : Fin 2) (List.mem_finRange _)
#print axioms endpoint_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
