module

public import CatalanCore.GNV.Witness.RowsLitFZ
public import CatalanCore.GNV.Witness.RowsLitZ

/-!
# Stage A chunk checks: FZlist_rel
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

theorem FZlist_rel_8 : ∀ j, j < 20 → FZlist.getD (160 + j) 0 = filtW (Zlist.getD (160 + j) 0) := by
  decide +kernel

theorem FZlist_rel_9 : ∀ j, j < 20 → FZlist.getD (180 + j) 0 = filtW (Zlist.getD (180 + j) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
