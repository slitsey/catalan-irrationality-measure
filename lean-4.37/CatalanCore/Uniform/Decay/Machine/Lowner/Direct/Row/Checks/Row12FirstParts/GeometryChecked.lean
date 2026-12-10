module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstParts.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12First
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem geometry_checked : geometryEqualCheck (data a ha hb ).format.geometry Lowner.Banded.Root.Row12First.geometry=true := by
  interval_cases a <;> decide +kernel +revert
#print axioms geometry_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12First
