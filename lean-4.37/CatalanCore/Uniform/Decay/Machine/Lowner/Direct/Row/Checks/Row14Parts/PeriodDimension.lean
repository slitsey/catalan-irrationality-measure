module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Parts.TopChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
#time theorem period_dimension : (data s hs).period.dimension=(data s hs).format.dimension := rfl
#print axioms period_dimension
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
