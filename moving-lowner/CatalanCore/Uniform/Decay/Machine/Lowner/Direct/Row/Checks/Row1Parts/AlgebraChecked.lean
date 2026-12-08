module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.FamilyChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem algebra_checked : data.format.algebraCheck data.lo data.hi=true :=
  format_check_of_parts data.format data.lo data.hi top_checked data.shape.common_checked family_checked
#print axioms algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
