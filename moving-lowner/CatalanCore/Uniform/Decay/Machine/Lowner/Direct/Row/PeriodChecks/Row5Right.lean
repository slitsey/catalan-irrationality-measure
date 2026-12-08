module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row5Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row5Right
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row5.RightU (KernelCache.factors RowCases.Row5Ends.rightCache.bits RowCases.Row5Ends.rightCache Lowner.Banded.Root.Row5.geometry (.reW Lowner.Banded.Root.Row5.values.J) (PeriodLiterals.restoredLo RowCases.Row5Ends.period true) (PeriodLiterals.restoredHi RowCases.Row5Ends.period true)) false false RowCases.Row5Ends.period.algebra.rightValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row5Right
