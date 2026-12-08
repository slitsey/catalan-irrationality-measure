module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row7Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Residual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.ResidualNumeric
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row7Family
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : RowPeriod.residualFromPieces ResidualKernel.check RowCases.Row7.FamilyU (KernelCache.factors RowCases.Row7.kernelCache.bits RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry (.reW Lowner.Banded.Root.Row7.values.J) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi)=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row7Family
