module

public import CatalanCore.GNV.Witness.RowsLitZ

/-!
# Stage A chunk checks: Zlist_rel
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

theorem Zlist_rel_12 : ∀ j, j < 20 → Zlist.getD ((240 + j)+1) 0 = chainStep wR 1429 278 (zbL.getD ((240 + j)+1) 0) (invL.getD (240 + j) 0) uW (Zlist.getD (240 + j) 0) := by
  decide +kernel

theorem Zlist_rel_13 : ∀ j, j < 20 → Zlist.getD ((260 + j)+1) 0 = chainStep wR 1429 278 (zbL.getD ((260 + j)+1) 0) (invL.getD (260 + j) 0) uW (Zlist.getD (260 + j) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
