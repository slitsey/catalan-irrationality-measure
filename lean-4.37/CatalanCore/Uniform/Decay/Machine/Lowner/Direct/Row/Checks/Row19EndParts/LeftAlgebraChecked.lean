module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19EndParts.LeftFamilyChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem left_algebra_checked : data.format.algebraCheck (RowPeriod.imageLo data dimension .left) (RowPeriod.imageHi data dimension .left)=true :=
  format_check_of_parts _ _ _ RowChecks.Row19.top_checked data.shape.common_checked
    (receipt_of_eq RowChecks.Row19.family_matched (fun f => f.algebraCheck (RowPeriod.imageLo data dimension .left) (RowPeriod.imageHi data dimension .left)) left_family_checked)
#print axioms left_algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Ends
