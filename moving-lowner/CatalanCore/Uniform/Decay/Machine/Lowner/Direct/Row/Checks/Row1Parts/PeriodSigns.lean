module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.PeriodDimension
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_signs : ((data.period.algebra.leftValue.hi<0 ∧ 0<data.period.algebra.rightValue.lo) ∨
    (data.period.algebra.rightValue.hi<0 ∧ 0<data.period.algebra.leftValue.lo)) := by decide +kernel
#print axioms period_signs
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
