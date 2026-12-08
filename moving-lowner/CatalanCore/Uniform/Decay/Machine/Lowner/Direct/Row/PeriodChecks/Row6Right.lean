module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row6Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row6Right
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row6.RightU (KernelCache.factors RowCases.Row6Ends.rightCache.bits RowCases.Row6Ends.rightCache Lowner.Banded.Root.Row6.geometry (.reW Lowner.Banded.Root.Row6.values.J) (PeriodLiterals.restoredLo RowCases.Row6Ends.period true) (PeriodLiterals.restoredHi RowCases.Row6Ends.period true)) false false RowCases.Row6Ends.period.algebra.rightValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row6Right
