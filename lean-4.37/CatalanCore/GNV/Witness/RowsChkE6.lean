module

public import CatalanCore.GNV.Witness.RowsLitQ

/-!
# Stage A chunk checks: EL_rel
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

theorem EL_rel_12 : ∀ j, j < 15 → EL.getD ((180 + j)+2) 0 = chebStep wR 1429 315 (EL.getD (180 + j) 0) (EL.getD ((180 + j)+1) 0) := by
  decide +kernel

theorem EL_rel_13 : ∀ j, j < 14 → EL.getD ((195 + j)+2) 0 = chebStep wR 1429 315 (EL.getD (195 + j) 0) (EL.getD ((195 + j)+1) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
