module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.ProgramMassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10Parts.TopChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Literals.Row10Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
theorem literal_family_checked : Lowner.Banded.Root.Row10.family.algebraCheck Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi=true :=
  family_check_of_receipts _ _ _ Lowner.Banded.Root.Row10.coordinate_check Lowner.Banded.Root.Row10.degree_check (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_0 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_1 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_2 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_3 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_4 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_5 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_6 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_7 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_8 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_9 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_10 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_11 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_12 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_13 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_14 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_15 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_16 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_17 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_18 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_19 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_20 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_21 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_22 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_23 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_24 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_25 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_26 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_27 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_28 (CheckedList.cons Lowner.Banded.Root.Row10.algebra_guard_29 CheckedList.nil))))))))))))))))))))))))))))))
theorem family_checked : (data a ha hb).format.family.algebraCheck Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi=true :=
  receipt_of_eq (family_matched a ha hb) (fun f => f.algebraCheck Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi) literal_family_checked
theorem algebra_checked : (data a ha hb).format.algebraCheck (data a ha hb).lo (data a ha hb).hi=true :=
  format_check_of_parts _ _ _ (top_checked a ha hb) (data a ha hb).shape.common_checked (family_checked a ha hb)
theorem literal_trace_checked : Lowner.Banded.Root.Row10.traceTable.check Lowner.Banded.Root.Row10.family Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi=true :=
  trace_check_of_receipts _ _ _ _ Lowner.Banded.Root.Row10.trace_manifest_check Lowner.Banded.Root.Row10.trace_chain_check (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_0 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_1 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_2 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_3 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_4 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_5 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_6 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_7 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_8 (CheckedList.cons Lowner.Banded.Root.Row10.trace_sample_9 CheckedList.nil)))))))))) Lowner.Banded.Root.Row10.coordinate_check
theorem trace_checked : (data a ha hb).program.trace.check (data a ha hb).format.family (data a ha hb).lo (data a ha hb).hi=true :=
  receipt_of_eq (family_matched a ha hb) (fun f => (data a ha hb).program.trace.check f (data a ha hb).lo (data a ha hb).hi) literal_trace_checked
theorem phase_checked : (data a ha hb).program.phase.check (data a ha hb).format.family (data a ha hb).lo (data a ha hb).hi=true :=
  receipt_of_eq (family_matched a ha hb) (fun f => (data a ha hb).program.phase.check f (data a ha hb).lo (data a ha hb).hi) Lowner.Banded.Root.Row10.phase_table_check
#time theorem program_checked : (data a ha hb).program.check (data a ha hb).rho (data a ha hb).loss (data a ha hb).lo (data a ha hb).hi (data a ha hb).intervals piInterval=true :=
  program_check_of_parts _ _ _ _ _ _ _ _ (algebra_checked a ha hb) (trace_checked a ha hb) LiteralChecks.Row10.literal_values_checked (phase_checked a ha hb)
#print axioms program_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10
