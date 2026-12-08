module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row14Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row14Right
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row14.RightU (KernelCache.factors RowCases.Row14Ends.rightCache.bits RowCases.Row14Ends.rightCache Lowner.Banded.Root.Row14.geometry (.reW Lowner.Banded.Root.Row14.values.J) (PeriodLiterals.restoredLo RowCases.Row14Ends.period true) (PeriodLiterals.restoredHi RowCases.Row14Ends.period true)) false false RowCases.Row14Ends.period.algebra.rightValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row14Right
