module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Parts.PeriodAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_coordinates_checked : RowPeriod.coordinateCheck data period_dimension=true := by
  change (decide (∀j : Fin Lowner.Banded.Root.Row19.n, Lowner.Banded.Root.Row19.boxLo j≤periodLiteralLo .wide j ∧ periodLiteralHi .wide j≤Lowner.Banded.Root.Row19.boxHi j))=true
  decide +kernel
#print axioms period_coordinates_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
