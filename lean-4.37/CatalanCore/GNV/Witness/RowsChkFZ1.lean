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

theorem FZlist_rel_2 : ∀ j, j < 20 → FZlist.getD (40 + j) 0 = filtW (Zlist.getD (40 + j) 0) := by
  decide +kernel

theorem FZlist_rel_3 : ∀ j, j < 20 → FZlist.getD (60 + j) 0 = filtW (Zlist.getD (60 + j) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
