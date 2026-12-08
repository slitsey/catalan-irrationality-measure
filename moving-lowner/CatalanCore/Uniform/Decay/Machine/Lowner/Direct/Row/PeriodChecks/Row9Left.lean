module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row9Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row9Left
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row9.LeftU (KernelCache.factors RowCases.Row9Ends.leftCache.bits RowCases.Row9Ends.leftCache Lowner.Banded.Root.Row9.geometry (.reW Lowner.Banded.Root.Row9.values.J) (PeriodLiterals.restoredLo RowCases.Row9Ends.period false) (PeriodLiterals.restoredHi RowCases.Row9Ends.period false)) false false RowCases.Row9Ends.period.algebra.leftValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row9Left
