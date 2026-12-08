module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.MassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row18
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row18
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row18Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodStructureTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
def periodLiteralLo (region : PeriodRegion) : Fin Lowner.Banded.Root.Row18.n → ℚ :=
  fun j => ((RowCases.Row18.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row18.period region) (RowPeriod.sourceHi RowCases.Row18.period region)).value.lo
def periodLiteralHi (region : PeriodRegion) : Fin Lowner.Banded.Root.Row18.n → ℚ :=
  fun j => ((RowCases.Row18.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row18.period region) (RowPeriod.sourceHi RowCases.Row18.period region)).value.hi
noncomputable abbrev data := RowCases.Row18.row  (HelperTables.Row18.helperSlots_checked)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18
