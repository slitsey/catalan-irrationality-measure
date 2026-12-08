module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10Parts.PeriodCoordinatesChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem period_cover_checked : Signs.expressionCoverCheck
    ((data a ha hb).format.geometry.characteristicRows.map (SolveAux.Period.substitute (RowPeriod.coordinateExpressions (data a ha hb) (period_dimension a ha hb))))
    (List.ofFn (data a ha hb).period.equations)=true := by
  apply periodCover_of_geometry (geometry_matched a ha hb) _ RowCases.Row10.period.coordinates (HEq.refl _)
  change Signs.expressionCoverCheck (Lowner.Banded.Root.Row10.geometry.characteristicRows.map (SolveAux.Period.substitute RowCases.Row10.period.coordinates)) (List.ofFn RowCases.Row10.period.equations)=true
  decide +kernel
#print axioms period_cover_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10
