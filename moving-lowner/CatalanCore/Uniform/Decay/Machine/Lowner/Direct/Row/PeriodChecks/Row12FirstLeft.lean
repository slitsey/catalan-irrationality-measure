module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row12FirstEnds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row12FirstLeft
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : packedNumericTest RowCases.Row12First.LeftU (KernelCache.factors RowCases.Row12FirstEnds.leftCache.bits RowCases.Row12FirstEnds.leftCache Lowner.Banded.Root.Row12First.geometry (.reW Lowner.Banded.Root.Row12First.values.J) (PeriodLiterals.restoredLo RowCases.Row12FirstEnds.period false) (PeriodLiterals.restoredHi RowCases.Row12FirstEnds.period false)) false false RowCases.Row12FirstEnds.period.algebra.leftValue=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row12FirstLeft
