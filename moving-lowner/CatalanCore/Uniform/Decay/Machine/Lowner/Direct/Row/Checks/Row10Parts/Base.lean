module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.MassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row10
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row10
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row10Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodStructureTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
def periodLiteralLo (region : PeriodRegion) : Fin Lowner.Banded.Root.Row10.n → ℚ :=
  fun j => ((RowCases.Row10.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row10.period region) (RowPeriod.sourceHi RowCases.Row10.period region)).value.lo
def periodLiteralHi (region : PeriodRegion) : Fin Lowner.Banded.Root.Row10.n → ℚ :=
  fun j => ((RowCases.Row10.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row10.period region) (RowPeriod.sourceHi RowCases.Row10.period region)).value.hi
noncomputable abbrev data := RowCases.Row10.row a ha hb (HelperTables.Row10.helperSlots_for_parameter a ha hb)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10
