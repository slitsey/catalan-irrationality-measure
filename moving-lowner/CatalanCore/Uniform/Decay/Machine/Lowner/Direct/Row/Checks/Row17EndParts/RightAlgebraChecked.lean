module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17EndParts.RightFamilyChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem right_algebra_checked : data.format.algebraCheck (RowPeriod.imageLo data dimension .right) (RowPeriod.imageHi data dimension .right)=true :=
  format_check_of_parts _ _ _ RowChecks.Row17.top_checked data.shape.common_checked
    (receipt_of_eq RowChecks.Row17.family_matched (fun f => f.algebraCheck (RowPeriod.imageLo data dimension .right) (RowPeriod.imageHi data dimension .right)) right_family_checked)
#print axioms right_algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17Ends
