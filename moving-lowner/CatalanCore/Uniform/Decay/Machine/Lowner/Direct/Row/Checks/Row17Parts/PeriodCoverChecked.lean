module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Parts.PeriodCoordinatesChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_cover_checked : Signs.expressionCoverCheck
    (data.format.geometry.characteristicRows.map (SolveAux.Period.substitute (RowPeriod.coordinateExpressions data period_dimension)))
    (List.ofFn data.period.equations)=true := by
  apply periodCover_of_geometry geometry_matched _ RowCases.Row17.period.coordinates (HEq.refl _)
  change Signs.expressionCoverCheck (Lowner.Banded.Root.Row17.geometry.characteristicRows.map (SolveAux.Period.substitute RowCases.Row17.period.coordinates)) (List.ofFn RowCases.Row17.period.equations)=true
  decide +kernel
#print axioms period_cover_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17
