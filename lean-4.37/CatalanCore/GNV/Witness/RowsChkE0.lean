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

theorem EL_rel_0 : ∀ j, j < 15 → EL.getD ((0 + j)+2) 0 = chebStep wR 1429 315 (EL.getD (0 + j) 0) (EL.getD ((0 + j)+1) 0) := by
  decide +kernel

theorem EL_rel_1 : ∀ j, j < 15 → EL.getD ((15 + j)+2) 0 = chebStep wR 1429 315 (EL.getD (15 + j) 0) (EL.getD ((15 + j)+1) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
