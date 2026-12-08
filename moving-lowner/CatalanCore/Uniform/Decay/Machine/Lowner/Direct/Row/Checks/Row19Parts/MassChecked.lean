module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.ProgramMassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Parts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time theorem mass_checked : shapeMassCheck data.shape (213/200)=true :=
  shapeMassCheck_of_geometry _ Lowner.Banded.Root.Row19.geometry (213/200) (congrArg GeometryFormat.e (geometry_matched)) (by norm_num [Lowner.Banded.Root.Row19.geometry])
#print axioms mass_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
