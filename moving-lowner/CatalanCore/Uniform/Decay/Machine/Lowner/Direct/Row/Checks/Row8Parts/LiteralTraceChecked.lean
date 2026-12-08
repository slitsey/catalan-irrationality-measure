module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.AlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem literal_trace_checked : Lowner.Banded.Root.Row8.traceTable.check Lowner.Banded.Root.Row8.family
    Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi=true :=
  trace_check_of_receipts _ _ _ _ Lowner.Banded.Root.Row8.trace_manifest_check
    Lowner.Banded.Root.Row8.trace_chain_check (CheckedList.cons Lowner.Banded.Root.Row8.trace_sample_0 (CheckedList.cons Lowner.Banded.Root.Row8.trace_sample_1 (CheckedList.cons Lowner.Banded.Root.Row8.trace_sample_2 (CheckedList.cons Lowner.Banded.Root.Row8.trace_sample_3 (CheckedList.cons Lowner.Banded.Root.Row8.trace_sample_4 (CheckedList.cons Lowner.Banded.Root.Row8.trace_sample_5 (CheckedList.cons Lowner.Banded.Root.Row8.trace_sample_6 (CheckedList.cons Lowner.Banded.Root.Row8.trace_sample_7 CheckedList.nil)))))))) Lowner.Banded.Root.Row8.coordinate_check
#print axioms literal_trace_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
