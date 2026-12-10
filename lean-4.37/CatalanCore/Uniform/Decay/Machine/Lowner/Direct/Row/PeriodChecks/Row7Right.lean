module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row7Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row7Right
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row7.RightU (KernelCache.factors RowCases.Row7Ends.rightCache.bits RowCases.Row7Ends.rightCache Lowner.Banded.Root.Row7.geometry (.reW Lowner.Banded.Root.Row7.values.J) (PeriodLiterals.restoredLo RowCases.Row7Ends.period true) (PeriodLiterals.restoredHi RowCases.Row7Ends.period true)) false false RowCases.Row7Ends.period.algebra.rightValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row7Right
