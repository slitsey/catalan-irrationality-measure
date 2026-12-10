module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.MassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row12First
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row12First
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row12FirstCheck
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodStructureTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12First
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
def periodLiteralLo (region : PeriodRegion) : Fin Lowner.Banded.Root.Row12First.n → ℚ :=
  fun j => ((RowCases.Row12First.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row12First.period region) (RowPeriod.sourceHi RowCases.Row12First.period region)).value.lo
def periodLiteralHi (region : PeriodRegion) : Fin Lowner.Banded.Root.Row12First.n → ℚ :=
  fun j => ((RowCases.Row12First.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row12First.period region) (RowPeriod.sourceHi RowCases.Row12First.period region)).value.hi
noncomputable abbrev data := RowCases.Row12First.row a ha hb (HelperTables.Row12First.helperSlots_for_parameter a ha hb)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12First
