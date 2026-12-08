module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row19.Cache
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Parts.PeriodSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Row19Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Boxes
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



#time theorem period_dimension : data.period.dimension=data.format.dimension := rfl

#time theorem period_coordinates_checked : RowPeriod.coordinateCheck data period_dimension=true :=
  RowChecks.Row19.period_coordinates_checked

#time theorem period_cover_checked : Signs.expressionCoverCheck
    (data.format.geometry.characteristicRows.map (SolveAux.Period.substitute
      (RowPeriod.coordinateExpressions data period_dimension)))
    (List.ofFn data.period.equations)=true := RowChecks.Row19.period_cover_checked

#time theorem period_algebra_checked : data.period.algebra.check data.period.equations=true :=
  RowChecks.Row19.period_algebra_checked

#time theorem period_wide_algebra_checked : data.format.algebraCheck
    (RowPeriod.imageLo data period_dimension .wide) (RowPeriod.imageHi data period_dimension .wide)=true :=
  RowChecks.Row19.period_wide_algebra_checked

#time theorem period_selection_checked : finiteLeafCheck data.format.geometry (.reW data.format.values.J)
    (RowPeriod.imageLo data period_dimension .wide) (RowPeriod.imageHi data period_dimension .wide)=true :=
  RowChecks.Row19.period_selection_checked

#time theorem left_cache_checked : factoryCacheCheck KernelCache.certifiedFactory
    (RowPeriod.endpointRow data period_dimension false)=true :=
  cacheCheck_of_literals _ Lowner.Banded.Root.Row19.geometry RowChecks.Row19.geometry_matched
    (EndCacheChecks.boxLo RowCases.Row19.period .left) (EndCacheChecks.boxHi RowCases.Row19.period .left)
    (HEq.refl _) (HEq.refl _) EndCacheChecks.Row19Actual.left_cache_checked

#time theorem right_cache_checked : factoryCacheCheck KernelCache.certifiedFactory
    (RowPeriod.endpointRow data period_dimension true)=true :=
  cacheCheck_of_literals _ Lowner.Banded.Root.Row19.geometry RowChecks.Row19.geometry_matched
    (EndCacheChecks.boxLo RowCases.Row19.period .right) (EndCacheChecks.boxHi RowCases.Row19.period .right)
    (HEq.refl _) (HEq.refl _) EndCacheChecks.Row19Actual.right_cache_checked

#print axioms left_cache_checked
#print axioms right_cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
