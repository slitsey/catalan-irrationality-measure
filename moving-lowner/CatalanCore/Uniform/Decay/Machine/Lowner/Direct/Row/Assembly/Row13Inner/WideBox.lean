module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row13Inner.PeriodBase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Boxes
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

theorem wide_box_checked : EndCacheChecks.boxCheck (data a ha hb ).period .wide
    Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi=true := by
  change EndCacheChecks.boxCheck RowCases.Row13InnerEnds.period .wide Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi=true
  decide +kernel

theorem wide_imageLo : RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide=Lowner.Banded.Root.Row13Inner.boxLo :=
  EndCacheChecks.imageLo_of_boxCheck (data a ha hb ) (period_dimension a ha hb ) .wide _ _ (wide_box_checked a ha hb )

theorem wide_imageHi : RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide=Lowner.Banded.Root.Row13Inner.boxHi :=
  EndCacheChecks.imageHi_of_boxCheck (data a ha hb ) (period_dimension a ha hb ) .wide _ _ (wide_box_checked a ha hb )


#print axioms wide_imageLo
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
