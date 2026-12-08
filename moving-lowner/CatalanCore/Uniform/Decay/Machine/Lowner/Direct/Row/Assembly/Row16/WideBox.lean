module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row16.PeriodBase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Boxes
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row16
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000


theorem wide_box_checked : EndCacheChecks.boxCheck data.period .wide
    Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi=true := by
  change EndCacheChecks.boxCheck RowCases.Row16Ends.period .wide Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi=true
  decide +kernel

theorem wide_imageLo : RowPeriod.imageLo data period_dimension .wide=Lowner.Banded.Root.Row16.boxLo :=
  EndCacheChecks.imageLo_of_boxCheck data period_dimension .wide _ _ wide_box_checked

theorem wide_imageHi : RowPeriod.imageHi data period_dimension .wide=Lowner.Banded.Root.Row16.boxHi :=
  EndCacheChecks.imageHi_of_boxCheck data period_dimension .wide _ _ wide_box_checked


#print axioms wide_imageLo
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row16
