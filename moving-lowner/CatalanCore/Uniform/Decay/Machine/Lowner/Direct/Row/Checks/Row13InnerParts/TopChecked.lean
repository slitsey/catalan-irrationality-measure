module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem top_checked : (data a ha hb ).format.geometry.topMatch=true :=
  receipt_of_eq (geometry_matched a ha hb ) GeometryFormat.topMatch Lowner.Banded.Root.Row13Inner.top_match
#print axioms top_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
