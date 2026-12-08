module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.Cache
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstParts.PeriodSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Row12FirstActual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Boxes
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem period_dimension : (data a ha hb ).period.dimension=(data a ha hb ).format.dimension := rfl

#time theorem period_coordinates_checked : RowPeriod.coordinateCheck (data a ha hb ) (period_dimension a ha hb )=true :=
  (RowChecks.Row12First.period_coordinates_checked a ha hb )

#time theorem period_cover_checked : Signs.expressionCoverCheck
    ((data a ha hb ).format.geometry.characteristicRows.map (SolveAux.Period.substitute
      (RowPeriod.coordinateExpressions (data a ha hb ) (period_dimension a ha hb ))))
    (List.ofFn (data a ha hb ).period.equations)=true := (RowChecks.Row12First.period_cover_checked a ha hb )

#time theorem period_algebra_checked : (data a ha hb ).period.algebra.check (data a ha hb ).period.equations=true :=
  (RowChecks.Row12First.period_algebra_checked a ha hb )

#time theorem period_wide_algebra_checked : (data a ha hb ).format.algebraCheck
    (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide)=true :=
  (RowChecks.Row12First.period_wide_algebra_checked a ha hb )

#time theorem period_selection_checked : finiteLeafCheck (data a ha hb ).format.geometry (.reW (data a ha hb ).format.values.J)
    (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide)=true :=
  (RowChecks.Row12First.period_selection_checked a ha hb )

#time theorem left_cache_checked : factoryCacheCheck KernelCache.certifiedFactory
    (RowPeriod.endpointRow (data a ha hb ) (period_dimension a ha hb ) false)=true :=
  cacheCheck_of_literals _ Lowner.Banded.Root.Row12First.geometry (RowChecks.Row12First.geometry_matched a ha hb )
    (EndCacheChecks.boxLo RowCases.Row12First.period .left) (EndCacheChecks.boxHi RowCases.Row12First.period .left)
    (HEq.refl _) (HEq.refl _) EndCacheChecks.Row12FirstActual.left_cache_checked

#time theorem right_cache_checked : factoryCacheCheck KernelCache.certifiedFactory
    (RowPeriod.endpointRow (data a ha hb ) (period_dimension a ha hb ) true)=true :=
  cacheCheck_of_literals _ Lowner.Banded.Root.Row12First.geometry (RowChecks.Row12First.geometry_matched a ha hb )
    (EndCacheChecks.boxLo RowCases.Row12First.period .right) (EndCacheChecks.boxHi RowCases.Row12First.period .right)
    (HEq.refl _) (HEq.refl _) EndCacheChecks.Row12FirstActual.right_cache_checked

#print axioms left_cache_checked
#print axioms right_cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
