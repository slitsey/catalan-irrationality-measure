module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row13Inner.Cache
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.PeriodSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Row13InnerActual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Boxes
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem period_dimension : (data a ha hb ).period.dimension=(data a ha hb ).format.dimension := rfl

#time theorem period_coordinates_checked : RowPeriod.coordinateCheck (data a ha hb ) (period_dimension a ha hb )=true :=
  (RowChecks.Row13Inner.period_coordinates_checked a ha hb )

#time theorem period_cover_checked : Signs.expressionCoverCheck
    ((data a ha hb ).format.geometry.characteristicRows.map (SolveAux.Period.substitute
      (RowPeriod.coordinateExpressions (data a ha hb ) (period_dimension a ha hb ))))
    (List.ofFn (data a ha hb ).period.equations)=true := (RowChecks.Row13Inner.period_cover_checked a ha hb )

#time theorem period_algebra_checked : (data a ha hb ).period.algebra.check (data a ha hb ).period.equations=true :=
  (RowChecks.Row13Inner.period_algebra_checked a ha hb )

#time theorem period_wide_algebra_checked : (data a ha hb ).format.algebraCheck
    (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide)=true :=
  (RowChecks.Row13Inner.period_wide_algebra_checked a ha hb )

#time theorem period_selection_checked : finiteLeafCheck (data a ha hb ).format.geometry (.reW (data a ha hb ).format.values.J)
    (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide)=true :=
  (RowChecks.Row13Inner.period_selection_checked a ha hb )

#time theorem left_cache_checked : factoryCacheCheck KernelCache.certifiedFactory
    (RowPeriod.endpointRow (data a ha hb ) (period_dimension a ha hb ) false)=true :=
  cacheCheck_of_literals _ Lowner.Banded.Root.Row13Inner.geometry (RowChecks.Row13Inner.geometry_matched a ha hb )
    (EndCacheChecks.boxLo RowCases.Row13Inner.period .left) (EndCacheChecks.boxHi RowCases.Row13Inner.period .left)
    (HEq.refl _) (HEq.refl _) EndCacheChecks.Row13InnerActual.left_cache_checked

#time theorem right_cache_checked : factoryCacheCheck KernelCache.certifiedFactory
    (RowPeriod.endpointRow (data a ha hb ) (period_dimension a ha hb ) true)=true :=
  cacheCheck_of_literals _ Lowner.Banded.Root.Row13Inner.geometry (RowChecks.Row13Inner.geometry_matched a ha hb )
    (EndCacheChecks.boxLo RowCases.Row13Inner.period .right) (EndCacheChecks.boxHi RowCases.Row13Inner.period .right)
    (HEq.refl _) (HEq.refl _) EndCacheChecks.Row13InnerActual.right_cache_checked

#print axioms left_cache_checked
#print axioms right_cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
