module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.ProgramChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Literals.Row8Rate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem literal_rate_checked : literalRateCheck (177/164) Lowner.Banded.Root.Row8.rate Lowner.Banded.Root.Row8.loss
    Lowner.Banded.Root.Row8.rateExpression Lowner.Banded.Root.Row8.rateClassification
    Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.intervals piInterval=true := LiteralChecks.Row8.literal_rate_checked
#print axioms literal_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
