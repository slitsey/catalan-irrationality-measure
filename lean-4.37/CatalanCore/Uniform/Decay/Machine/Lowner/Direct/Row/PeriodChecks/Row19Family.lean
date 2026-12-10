module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row19Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Residual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.ResidualNumeric
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row19Family
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : RowPeriod.residualFromPieces ResidualKernel.check RowCases.Row19.FamilyU (KernelCache.factors RowCases.Row19.kernelCache.bits RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry (.reW Lowner.Banded.Root.Row19.values.J) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi)=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodChecks.Row19Family
