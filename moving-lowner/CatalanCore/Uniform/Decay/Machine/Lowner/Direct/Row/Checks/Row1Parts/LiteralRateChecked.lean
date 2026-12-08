module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.MassChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem literal_rate_checked : literalRateCheck (187/160) Lowner.Banded.Root.Row1.rate Lowner.Banded.Root.Row1.loss
    Lowner.Banded.Root.Row1.rateExpression Lowner.Banded.Root.Row1.rateClassification
    Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi data.intervals piInterval=true := by decide +kernel
#print axioms literal_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
