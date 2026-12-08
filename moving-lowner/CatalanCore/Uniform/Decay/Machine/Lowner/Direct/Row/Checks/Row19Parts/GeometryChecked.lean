module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Parts.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem geometry_checked : geometryEqualCheck data.format.geometry Lowner.Banded.Root.Row19.geometry=true := by
  decide +kernel
#print axioms geometry_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
