module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.ValuesChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem program_checked : (data a ha hb).program.check (data a ha hb).rho (data a ha hb).loss
    (data a ha hb).lo (data a ha hb).hi (data a ha hb).intervals piInterval=true :=
  program_check_of_parts _ _ _ _ _ _ _ _ (algebra_checked a ha hb) (trace_checked a ha hb)
    literal_values_checked (phase_checked a ha hb)
#print axioms program_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
