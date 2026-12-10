module

public import CatalanCore.GNV.Witness.RowsLitFM
public import CatalanCore.GNV.Witness.RowsLitM

/-!
# Stage A chunk checks: FMlist_rel
-/

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option profiler true
set_option profiler.threshold 500

open Polynomial CatalanMeasure.Parametric

namespace CatalanCore.GNV.Witness

theorem FMlist_rel_10 : ∀ j, j < 20 → FMlist.getD (200 + j) 0 = filtW (Mlist.getD (200 + j) 0) := by
  decide +kernel

theorem FMlist_rel_11 : ∀ j, j < 20 → FMlist.getD (220 + j) 0 = filtW (Mlist.getD (220 + j) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
