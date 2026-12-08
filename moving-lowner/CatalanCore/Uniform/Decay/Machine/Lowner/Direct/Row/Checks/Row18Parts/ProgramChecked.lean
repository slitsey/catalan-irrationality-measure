module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.ProgramMassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row18Parts.TopChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Literals.Row18Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem literal_family_checked : Lowner.Banded.Root.Row18.family.algebraCheck Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi=true :=
  family_check_of_receipts _ _ _ Lowner.Banded.Root.Row18.coordinate_check Lowner.Banded.Root.Row18.degree_check (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_0 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_1 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_2 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_3 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_4 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_5 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_6 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_7 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_8 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_9 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_10 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_11 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_12 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_13 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_14 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_15 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_16 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_17 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_18 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_19 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_20 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_21 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_22 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_23 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_24 (CheckedList.cons Lowner.Banded.Root.Row18.algebra_guard_25 CheckedList.nil))))))))))))))))))))))))))
theorem family_checked : data.format.family.algebraCheck Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi=true :=
  receipt_of_eq (family_matched) (fun f => f.algebraCheck Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi) literal_family_checked
theorem algebra_checked : data.format.algebraCheck data.lo data.hi=true :=
  format_check_of_parts _ _ _ (top_checked) data.shape.common_checked (family_checked)
theorem literal_trace_checked : Lowner.Banded.Root.Row18.traceTable.check Lowner.Banded.Root.Row18.family Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi=true :=
  trace_check_of_receipts _ _ _ _ Lowner.Banded.Root.Row18.trace_manifest_check Lowner.Banded.Root.Row18.trace_chain_check (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_0 (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_1 (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_2 (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_3 (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_4 (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_5 (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_6 (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_7 (CheckedList.cons Lowner.Banded.Root.Row18.trace_sample_8 CheckedList.nil))))))))) Lowner.Banded.Root.Row18.coordinate_check
theorem trace_checked : data.program.trace.check data.format.family data.lo data.hi=true :=
  receipt_of_eq (family_matched) (fun f => data.program.trace.check f data.lo data.hi) literal_trace_checked
theorem phase_checked : data.program.phase.check data.format.family data.lo data.hi=true :=
  receipt_of_eq (family_matched) (fun f => data.program.phase.check f data.lo data.hi) Lowner.Banded.Root.Row18.phase_table_check
#time theorem program_checked : data.program.check data.rho data.loss data.lo data.hi data.intervals piInterval=true :=
  program_check_of_parts _ _ _ _ _ _ _ _ (algebra_checked) (trace_checked) LiteralChecks.Row18.literal_values_checked (phase_checked)
#print axioms program_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18
