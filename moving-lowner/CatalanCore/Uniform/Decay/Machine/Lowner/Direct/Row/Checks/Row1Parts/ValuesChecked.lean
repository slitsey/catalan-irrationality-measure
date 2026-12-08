module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.PhaseChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem values_checked : data.format.values.check data.rho data.loss data.lo data.hi data.intervals piInterval=true := by decide +kernel
#print axioms values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
