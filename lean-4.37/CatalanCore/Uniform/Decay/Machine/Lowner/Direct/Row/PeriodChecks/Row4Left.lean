module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row4Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row4Left
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row4.LeftU (KernelCache.factors RowCases.Row4Ends.leftCache.bits RowCases.Row4Ends.leftCache Lowner.Banded.Root.Row4.geometry (.reW Lowner.Banded.Root.Row4.values.J) (PeriodLiterals.restoredLo RowCases.Row4Ends.period false) (PeriodLiterals.restoredHi RowCases.Row4Ends.period false)) false false RowCases.Row4Ends.period.algebra.leftValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row4Left
