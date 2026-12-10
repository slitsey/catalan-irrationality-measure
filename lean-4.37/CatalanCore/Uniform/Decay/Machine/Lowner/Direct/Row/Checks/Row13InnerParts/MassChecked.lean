module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.ProgramMassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem mass_checked : shapeMassCheck (data a ha hb ).shape (15/14)=true :=
  shapeMassCheck_of_geometry _ Lowner.Banded.Root.Row13Inner.geometry (15/14) (congrArg GeometryFormat.e (geometry_matched a ha hb )) (by norm_num [Lowner.Banded.Root.Row13Inner.geometry])
#print axioms mass_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
