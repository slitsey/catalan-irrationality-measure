module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8EndParts.RightFamilyChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem right_algebra_checked : (data a ha hb).format.algebraCheck (RowPeriod.imageLo (data a ha hb) (dimension a ha hb) .right) (RowPeriod.imageHi (data a ha hb) (dimension a ha hb) .right)=true :=
  format_check_of_parts _ _ _ (RowChecks.Row8.top_checked a ha hb) (data a ha hb).shape.common_checked
    (receipt_of_eq (RowChecks.Row8.family_matched a ha hb) (fun f => f.algebraCheck rightLo rightHi) right_family_checked)
#print axioms right_algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8Ends
