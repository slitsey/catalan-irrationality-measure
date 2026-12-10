module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.GeometryChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem geometry_matched : (data a ha hb ).format.geometry=Lowner.Banded.Root.Row13Inner.geometry :=
  geometryEqualCheck_sound _ _ (geometry_checked a ha hb )
#time theorem family_matched : (data a ha hb ).format.family=Lowner.Banded.Root.Row13Inner.family :=
  eq_of_heq (geometryFamily_heq (geometry_matched a ha hb ))
#print axioms family_matched
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
