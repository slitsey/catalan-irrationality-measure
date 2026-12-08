module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row10Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row10Right
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row10.RightU (KernelCache.factors RowCases.Row10Ends.rightCache.bits RowCases.Row10Ends.rightCache Lowner.Banded.Root.Row10.geometry (.reW Lowner.Banded.Root.Row10.values.J) (PeriodLiterals.restoredLo RowCases.Row10Ends.period true) (PeriodLiterals.restoredHi RowCases.Row10Ends.period true)) false false RowCases.Row10Ends.period.algebra.rightValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row10Right
