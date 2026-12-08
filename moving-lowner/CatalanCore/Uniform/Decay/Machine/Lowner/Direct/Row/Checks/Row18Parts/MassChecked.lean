module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.ProgramMassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row18Parts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time theorem mass_checked : shapeMassCheck data.shape (3456/3209)=true :=
  shapeMassCheck_of_geometry _ Lowner.Banded.Root.Row18.geometry (3456/3209) (congrArg GeometryFormat.e (geometry_matched)) (by norm_num [Lowner.Banded.Root.Row18.geometry])
#print axioms mass_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18
