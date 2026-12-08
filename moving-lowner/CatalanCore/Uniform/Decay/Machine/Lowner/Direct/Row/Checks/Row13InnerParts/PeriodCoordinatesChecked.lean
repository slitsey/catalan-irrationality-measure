module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.PeriodAlgebraChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem period_coordinates_checked : RowPeriod.coordinateCheck (data a ha hb ) (period_dimension a ha hb )=true := by
  change (decide (∀j : Fin Lowner.Banded.Root.Row13Inner.n, Lowner.Banded.Root.Row13Inner.boxLo j≤periodLiteralLo .wide j ∧ periodLiteralHi .wide j≤Lowner.Banded.Root.Row13Inner.boxHi j))=true
  decide +kernel
#print axioms period_coordinates_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
