module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4Parts.PeriodCoordinatesChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
#time theorem period_cover_checked : Signs.expressionCoverCheck
    ((data s hs).format.geometry.characteristicRows.map (SolveAux.Period.substitute (RowPeriod.coordinateExpressions (data s hs) (period_dimension s hs))))
    (List.ofFn (data s hs).period.equations)=true := by
  apply periodCover_of_geometry (geometry_matched s hs) _ RowCases.Row4.period.coordinates (HEq.refl _)
  change Signs.expressionCoverCheck (Lowner.Banded.Root.Row4.geometry.characteristicRows.map (SolveAux.Period.substitute RowCases.Row4.period.coordinates)) (List.ofFn RowCases.Row4.period.equations)=true
  decide +kernel
#print axioms period_cover_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4
