module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryTransport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row1
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row1Check
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
noncomputable abbrev data := RowCases.Row1.row
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
