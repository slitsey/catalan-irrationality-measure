module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.TopChecked
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row8Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodStructureTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
def periodLiteralLo (region : PeriodRegion) : Fin Lowner.Banded.Root.Row8.n → ℚ :=
  fun j => ((RowCases.Row8.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row8.period region) (RowPeriod.sourceHi RowCases.Row8.period region)).value.lo
def periodLiteralHi (region : PeriodRegion) : Fin Lowner.Banded.Root.Row8.n → ℚ :=
  fun j => ((RowCases.Row8.period.coordinates j).enclosure (RowPeriod.sourceLo RowCases.Row8.period region) (RowPeriod.sourceHi RowCases.Row8.period region)).value.hi
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
