module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13InnerEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Residual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.ResidualNumeric
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row13InnerFamily
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : RowPeriod.residualFromPieces ResidualKernel.check RowCases.Row13Inner.FamilyU (KernelCache.factors RowCases.Row13Inner.kernelCache.bits RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry (.reW Lowner.Banded.Root.Row13Inner.values.J) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi)=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row13InnerFamily
