module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row3
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryChecks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.LiteralChecks.Row3
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option profiler true
#time theorem literal_values_checked : Lowner.Banded.Root.Row3.values.check Lowner.Banded.Root.Row3.rho Lowner.Banded.Root.Row3.loss
    Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.intervals piInterval=true := by
  decide +kernel
#print axioms literal_values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.LiteralChecks.Row3
