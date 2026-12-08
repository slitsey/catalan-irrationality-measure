module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13InnerEnds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row13InnerLeft
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row13Inner.LeftU (KernelCache.factors RowCases.Row13InnerEnds.leftCache.bits RowCases.Row13InnerEnds.leftCache Lowner.Banded.Root.Row13Inner.geometry (.reW Lowner.Banded.Root.Row13Inner.values.J) (PeriodLiterals.restoredLo RowCases.Row13InnerEnds.period false) (PeriodLiterals.restoredHi RowCases.Row13InnerEnds.period false)) false false RowCases.Row13InnerEnds.period.algebra.leftValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row13InnerLeft
