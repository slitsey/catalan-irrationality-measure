module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4Parts.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
#time theorem geometry_checked : geometryEqualCheck (data s hs).format.geometry Lowner.Banded.Root.Row4.geometry=true := by
  rcases hs with rfl | rfl <;> decide +kernel
#print axioms geometry_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
