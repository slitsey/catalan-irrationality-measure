module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row5.Cache
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row5Parts.PeriodSelectionChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Row5Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Boxes
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row5
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

#time theorem period_dimension : (data s hs).period.dimension=(data s hs).format.dimension := rfl

#time theorem period_coordinates_checked : RowPeriod.coordinateCheck (data s hs) (period_dimension s hs)=true :=
  (RowChecks.Row5.period_coordinates_checked s hs)

#time theorem period_cover_checked : Signs.expressionCoverCheck
    ((data s hs).format.geometry.characteristicRows.map (SolveAux.Period.substitute
      (RowPeriod.coordinateExpressions (data s hs) (period_dimension s hs))))
    (List.ofFn (data s hs).period.equations)=true := (RowChecks.Row5.period_cover_checked s hs)

#time theorem period_algebra_checked : (data s hs).period.algebra.check (data s hs).period.equations=true :=
  (RowChecks.Row5.period_algebra_checked s hs)

#time theorem period_wide_algebra_checked : (data s hs).format.algebraCheck
    (RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide)=true :=
  (RowChecks.Row5.period_wide_algebra_checked s hs)

#time theorem period_selection_checked : finiteLeafCheck (data s hs).format.geometry (.reW (data s hs).format.values.J)
    (RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide)=true :=
  (RowChecks.Row5.period_selection_checked s hs)

#time theorem left_cache_checked : factoryCacheCheck KernelCache.certifiedFactory
    (RowPeriod.endpointRow (data s hs) (period_dimension s hs) false)=true :=
  cacheCheck_of_literals _ Lowner.Banded.Root.Row5.geometry (RowChecks.Row5.geometry_matched s hs)
    (EndCacheChecks.boxLo RowCases.Row5.period .left) (EndCacheChecks.boxHi RowCases.Row5.period .left)
    (HEq.refl _) (HEq.refl _) EndCacheChecks.Row5Actual.left_cache_checked

#time theorem right_cache_checked : factoryCacheCheck KernelCache.certifiedFactory
    (RowPeriod.endpointRow (data s hs) (period_dimension s hs) true)=true :=
  cacheCheck_of_literals _ Lowner.Banded.Root.Row5.geometry (RowChecks.Row5.geometry_matched s hs)
    (EndCacheChecks.boxLo RowCases.Row5.period .right) (EndCacheChecks.boxHi RowCases.Row5.period .right)
    (HEq.refl _) (HEq.refl _) EndCacheChecks.Row5Actual.right_cache_checked

#print axioms left_cache_checked
#print axioms right_cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row5
