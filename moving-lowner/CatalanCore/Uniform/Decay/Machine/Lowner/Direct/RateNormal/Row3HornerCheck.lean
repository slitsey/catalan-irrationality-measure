module
public meta import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.KernelDecide
import all Init.Data.Rat.Basic
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row3
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.HornerExecutable
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Data
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Horner
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner.Checks.Row3
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option profiler true
#time theorem normalized_rate_checked : literalCheck (94/87) Lowner.Banded.Root.Row3.rate Lowner.Banded.Root.Row3.loss
    Lowner.Banded.Root.Row3.rateExpression Lowner.Banded.Root.Row3.rateClassification Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval=true := by
  kernel_decide_all
#print axioms normalized_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner.Checks.Row3
