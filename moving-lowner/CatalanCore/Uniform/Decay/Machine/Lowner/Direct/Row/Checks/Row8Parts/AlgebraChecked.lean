module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.TopChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem algebra_checked : (data a ha hb).format.algebraCheck (data a ha hb).lo (data a ha hb).hi=true :=
  format_check_of_parts _ _ _ (top_checked a ha hb) (data a ha hb).shape.common_checked (family_checked a ha hb)
#print axioms algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
