module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.MassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row4
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row4
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row4Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodStructureTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
def periodLiteralLo (region : PeriodRegion) : Fin Lowner.Banded.Root.Row4.n → ℚ :=
  fun j => ((RowCases.Row4.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row4.period region) (RowPeriod.sourceHi RowCases.Row4.period region)).value.lo
def periodLiteralHi (region : PeriodRegion) : Fin Lowner.Banded.Root.Row4.n → ℚ :=
  fun j => ((RowCases.Row4.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row4.period region) (RowPeriod.sourceHi RowCases.Row4.period region)).value.hi
noncomputable abbrev data := RowCases.Row4.row s hs (HelperTables.Row4.helperSlots_for_parameter s hs)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
