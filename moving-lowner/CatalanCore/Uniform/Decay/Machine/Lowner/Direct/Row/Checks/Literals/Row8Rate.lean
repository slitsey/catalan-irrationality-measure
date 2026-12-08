module
public meta import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.KernelDecide
import all Init.Data.Rat.Basic
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row8
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryChecks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.LiteralChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option profiler true
#time theorem literal_rate_checked : literalRateCheck (177/164) Lowner.Banded.Root.Row8.rate Lowner.Banded.Root.Row8.loss
    Lowner.Banded.Root.Row8.rateExpression Lowner.Banded.Root.Row8.rateClassification Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval=true := by
  kernel_decide_all
#print axioms literal_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.LiteralChecks.Row8
