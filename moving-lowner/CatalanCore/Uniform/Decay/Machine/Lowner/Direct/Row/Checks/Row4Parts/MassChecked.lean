module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.ProgramMassTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4Parts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
#time theorem mass_checked : shapeMassCheck (data s hs).shape (94/87)=true :=
  shapeMassCheck_of_geometry _ Lowner.Banded.Root.Row4.geometry (94/87) (congrArg GeometryFormat.e (geometry_matched s hs)) (by norm_num [Lowner.Banded.Root.Row4.geometry])
#print axioms mass_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
