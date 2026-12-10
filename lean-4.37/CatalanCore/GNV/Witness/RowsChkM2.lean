module

public import CatalanCore.GNV.Witness.RowsLitM

/-!
# Stage A chunk checks: Mlist_rel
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

theorem Mlist_rel_4 : ∀ j, j < 20 → Mlist.getD ((80 + j)+1) 0 = chainStep wR 1429 278 (bML.getD ((80 + j)+1) 0) (msL.getD (80 + j) 0) uW (Mlist.getD (80 + j) 0) := by
  decide +kernel

theorem Mlist_rel_5 : ∀ j, j < 20 → Mlist.getD ((100 + j)+1) 0 = chainStep wR 1429 278 (bML.getD ((100 + j)+1) 0) (msL.getD (100 + j) 0) uW (Mlist.getD (100 + j) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
