module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Parts.GeometryChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem geometry_matched : data.format.geometry=Lowner.Banded.Root.Row19.geometry :=
  geometryEqualCheck_sound _ _ geometry_checked
#time theorem family_matched : data.format.family=Lowner.Banded.Root.Row19.family :=
  eq_of_heq (geometryFamily_heq geometry_matched)
#print axioms family_matched
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
