module

public import CatalanCore.GNV.Witness.RowsLitQ

/-!
# Stage A chunk checks: QL_rel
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

theorem QL_rel_10 : ∀ j, j < 15 → QL.getD ((150 + j)+2) 0 = chebStep wR 1429 315 (QL.getD (150 + j) 0) (QL.getD ((150 + j)+1) 0) := by
  decide +kernel

theorem QL_rel_11 : ∀ j, j < 15 → QL.getD ((165 + j)+2) 0 = chebStep wR 1429 315 (QL.getD (165 + j) 0) (QL.getD ((165 + j)+1) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
