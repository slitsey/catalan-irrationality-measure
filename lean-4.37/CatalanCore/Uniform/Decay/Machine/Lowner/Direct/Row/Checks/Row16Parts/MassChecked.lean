module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.ProgramMassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row16Parts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time theorem mass_checked : shapeMassCheck data.shape (1504/1345)=true :=
  shapeMassCheck_of_geometry _ Lowner.Banded.Root.Row16.geometry (1504/1345) (congrArg GeometryFormat.e (geometry_matched)) (by norm_num [Lowner.Banded.Root.Row16.geometry])
#print axioms mass_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16
