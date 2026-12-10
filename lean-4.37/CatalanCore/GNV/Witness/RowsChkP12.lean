module

public import CatalanCore.GNV.Witness.RowsLitP
public import CatalanCore.GNV.Witness.RowsLitQ
public import CatalanCore.GNV.Witness.RowsLitFM

/-!
# Stage A chunk checks: PFMlist_rel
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

theorem PFMlist_rel_24 : ∀ j, j < 6 → PFMlist.getD (144 + j) 0 = prodW 232 (decode wR 315 (Prow (144 + j))) FMlist := by
  decide +kernel

theorem PFMlist_rel_25 : ∀ j, j < 6 → PFMlist.getD (150 + j) 0 = prodW 232 (decode wR 315 (Prow (150 + j))) FMlist := by
  decide +kernel

end CatalanCore.GNV.Witness
