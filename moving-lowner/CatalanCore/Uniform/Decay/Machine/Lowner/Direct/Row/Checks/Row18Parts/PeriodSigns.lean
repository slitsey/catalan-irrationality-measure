module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row18Parts.PeriodDimension
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_signs : ((data.period.algebra.leftValue.hi<0 ∧ 0<data.period.algebra.rightValue.lo) ∨ (data.period.algebra.rightValue.hi<0 ∧ 0<data.period.algebra.leftValue.lo)) := by
  change ((RowCases.Row18.period.algebra.leftValue.hi<0 ∧ 0<RowCases.Row18.period.algebra.rightValue.lo) ∨ (RowCases.Row18.period.algebra.rightValue.hi<0 ∧ 0<RowCases.Row18.period.algebra.leftValue.lo))
  decide +kernel
#print axioms period_signs
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18
