module
public meta import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.KernelDecide
import all Init.Data.Rat.Basic
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row9
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryChecks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.LiteralChecks.Row9
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option profiler true
#time theorem literal_values_checked : Lowner.Banded.Root.Row9.values.check Lowner.Banded.Root.Row9.rho Lowner.Banded.Root.Row9.loss
    Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval=true := by
  kernel_decide_all
#print axioms literal_values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.LiteralChecks.Row9
