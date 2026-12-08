module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.ProgramMassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Parts.TopChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Literals.Row14Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
theorem literal_family_checked : Lowner.Banded.Root.Row14.family.algebraCheck Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi=true :=
  family_check_of_receipts _ _ _ Lowner.Banded.Root.Row14.coordinate_check Lowner.Banded.Root.Row14.degree_check (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_0 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_1 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_2 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_3 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_4 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_5 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_6 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_7 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_8 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_9 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_10 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_11 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_12 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_13 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_14 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_15 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_16 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_17 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_18 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_19 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_20 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_21 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_22 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_23 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_24 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_25 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_26 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_27 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_28 (CheckedList.cons Lowner.Banded.Root.Row14.algebra_guard_29 CheckedList.nil))))))))))))))))))))))))))))))
theorem family_checked : (data s hs).format.family.algebraCheck Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi=true :=
  receipt_of_eq (family_matched s hs) (fun f => f.algebraCheck Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi) literal_family_checked
theorem algebra_checked : (data s hs).format.algebraCheck (data s hs).lo (data s hs).hi=true :=
  format_check_of_parts _ _ _ (top_checked s hs) (data s hs).shape.common_checked (family_checked s hs)
theorem literal_trace_checked : Lowner.Banded.Root.Row14.traceTable.check Lowner.Banded.Root.Row14.family Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi=true :=
  trace_check_of_receipts _ _ _ _ Lowner.Banded.Root.Row14.trace_manifest_check Lowner.Banded.Root.Row14.trace_chain_check (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_0 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_1 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_2 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_3 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_4 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_5 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_6 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_7 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_8 (CheckedList.cons Lowner.Banded.Root.Row14.trace_sample_9 CheckedList.nil)))))))))) Lowner.Banded.Root.Row14.coordinate_check
theorem trace_checked : (data s hs).program.trace.check (data s hs).format.family (data s hs).lo (data s hs).hi=true :=
  receipt_of_eq (family_matched s hs) (fun f => (data s hs).program.trace.check f (data s hs).lo (data s hs).hi) literal_trace_checked
theorem phase_checked : (data s hs).program.phase.check (data s hs).format.family (data s hs).lo (data s hs).hi=true :=
  receipt_of_eq (family_matched s hs) (fun f => (data s hs).program.phase.check f (data s hs).lo (data s hs).hi) Lowner.Banded.Root.Row14.phase_table_check
#time theorem program_checked : (data s hs).program.check (data s hs).rho (data s hs).loss (data s hs).lo (data s hs).hi (data s hs).intervals piInterval=true :=
  program_check_of_parts _ _ _ _ _ _ _ _ (algebra_checked s hs) (trace_checked s hs) LiteralChecks.Row14.literal_values_checked (phase_checked s hs)
#print axioms program_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
