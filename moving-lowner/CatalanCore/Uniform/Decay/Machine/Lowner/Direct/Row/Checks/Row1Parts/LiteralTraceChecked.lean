module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.AlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem literal_trace_checked : Lowner.Banded.Root.Row1.traceTable.check Lowner.Banded.Root.Row1.family Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi=true :=
  trace_check_of_receipts Lowner.Banded.Root.Row1.traceTable Lowner.Banded.Root.Row1.family Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi
    Lowner.Banded.Root.Row1.trace_manifest_check Lowner.Banded.Root.Row1.trace_chain_check
    (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_0 (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_1 (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_2 (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_3 (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_4 (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_5 (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_6 (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_7 (CheckedList.cons Lowner.Banded.Root.Row1.trace_sample_8 CheckedList.nil))))))))) Lowner.Banded.Root.Row1.coordinate_check

#print axioms literal_trace_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
