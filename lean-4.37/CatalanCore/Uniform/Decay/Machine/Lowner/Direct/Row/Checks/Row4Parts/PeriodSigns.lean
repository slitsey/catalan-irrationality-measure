module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4Parts.PeriodDimension
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
#time theorem period_signs : (((data s hs).period.algebra.leftValue.hi<0 ∧ 0<(data s hs).period.algebra.rightValue.lo) ∨ ((data s hs).period.algebra.rightValue.hi<0 ∧ 0<(data s hs).period.algebra.leftValue.lo)) := by
  change ((RowCases.Row4.period.algebra.leftValue.hi<0 ∧ 0<RowCases.Row4.period.algebra.rightValue.lo) ∨ (RowCases.Row4.period.algebra.rightValue.hi<0 ∧ 0<RowCases.Row4.period.algebra.leftValue.lo))
  decide +kernel
#print axioms period_signs
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
