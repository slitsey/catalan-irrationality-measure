module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row12FirstEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Residual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.ResidualNumeric
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row12FirstFamily
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : RowPeriod.residualFromPieces ResidualKernel.check RowCases.Row12First.FamilyU (KernelCache.factors RowCases.Row12First.kernelCache.bits RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry (.reW Lowner.Banded.Root.Row12First.values.J) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi)=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row12FirstFamily
