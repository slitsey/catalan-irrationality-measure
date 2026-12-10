module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row14.PeriodBase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Boxes
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)

theorem wide_box_checked : EndCacheChecks.boxCheck (data s hs).period .wide
    Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi=true := by
  change EndCacheChecks.boxCheck RowCases.Row14Ends.period .wide Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi=true
  decide +kernel

theorem wide_imageLo : RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide=Lowner.Banded.Root.Row14.boxLo :=
  EndCacheChecks.imageLo_of_boxCheck (data s hs) (period_dimension s hs) .wide _ _ (wide_box_checked s hs)

theorem wide_imageHi : RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide=Lowner.Banded.Root.Row14.boxHi :=
  EndCacheChecks.imageHi_of_boxCheck (data s hs) (period_dimension s hs) .wide _ _ (wide_box_checked s hs)


#print axioms wide_imageLo
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
