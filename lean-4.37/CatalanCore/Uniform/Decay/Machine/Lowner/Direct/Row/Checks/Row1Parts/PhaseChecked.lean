module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.TraceChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem phase_checked : data.program.phase.check data.format.family data.lo data.hi=true :=
  receipt_of_eq family_matched (fun f => data.program.phase.check f data.lo data.hi) Lowner.Banded.Root.Row1.phase_table_check
#print axioms phase_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
