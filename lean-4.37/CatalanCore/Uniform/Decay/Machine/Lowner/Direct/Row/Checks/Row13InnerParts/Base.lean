module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.MassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13Inner
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row13Inner
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row13InnerCheck
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodStructureTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
def periodLiteralLo (region : PeriodRegion) : Fin Lowner.Banded.Root.Row13Inner.n → ℚ :=
  fun j => ((RowCases.Row13Inner.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row13Inner.period region) (RowPeriod.sourceHi RowCases.Row13Inner.period region)).value.lo
def periodLiteralHi (region : PeriodRegion) : Fin Lowner.Banded.Root.Row13Inner.n → ℚ :=
  fun j => ((RowCases.Row13Inner.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row13Inner.period region) (RowPeriod.sourceHi RowCases.Row13Inner.period region)).value.hi
noncomputable abbrev data := RowCases.Row13Inner.row a ha hb (HelperTables.Row13Inner.helperSlots_for_parameter a ha hb)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
