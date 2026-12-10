module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.TraceChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem phase_checked : (data a ha hb).program.phase.check (data a ha hb).format.family (data a ha hb).lo (data a ha hb).hi=true :=
  receipt_of_eq (family_matched a ha hb) (fun f => (data a ha hb).program.phase.check f (data a ha hb).lo (data a ha hb).hi) Lowner.Banded.Root.Row8.phase_table_check
#print axioms phase_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
