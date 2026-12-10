module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.PeriodDimension
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem period_signs : (((data a ha hb ).period.algebra.leftValue.hi<0 ∧ 0<(data a ha hb ).period.algebra.rightValue.lo) ∨ ((data a ha hb ).period.algebra.rightValue.hi<0 ∧ 0<(data a ha hb ).period.algebra.leftValue.lo)) := by
  change ((RowCases.Row13Inner.period.algebra.leftValue.hi<0 ∧ 0<RowCases.Row13Inner.period.algebra.rightValue.lo) ∨ (RowCases.Row13Inner.period.algebra.rightValue.hi<0 ∧ 0<RowCases.Row13Inner.period.algebra.leftValue.lo))
  decide +kernel
#print axioms period_signs
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
