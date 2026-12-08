module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.MassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row16
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row16
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row16Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodStructureTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
def periodLiteralLo (region : PeriodRegion) : Fin Lowner.Banded.Root.Row16.n → ℚ :=
  fun j => ((RowCases.Row16.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row16.period region) (RowPeriod.sourceHi RowCases.Row16.period region)).value.lo
def periodLiteralHi (region : PeriodRegion) : Fin Lowner.Banded.Root.Row16.n → ℚ :=
  fun j => ((RowCases.Row16.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row16.period region) (RowPeriod.sourceHi RowCases.Row16.period region)).value.hi
noncomputable abbrev data := RowCases.Row16.row  (HelperTables.Row16.helperSlots_checked)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16
