module

public import CatalanCore.GNV.Witness.RowsLitD
public import CatalanCore.GNV.Witness.RowsLitQ
public import CatalanCore.GNV.Witness.RowsLitFZ

/-!
# Stage A chunk checks: DFZlist_rel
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

theorem DFZlist_rel_6 : ∀ j, j < 5 → DFZlist.getD (30 + j) 0 = prodW 232 (decode wR 315 (Drow (30 + j))) FZlist := by
  decide +kernel

theorem DFZlist_rel_7 : ∀ j, j < 5 → DFZlist.getD (35 + j) 0 = prodW 232 (decode wR 315 (Drow (35 + j))) FZlist := by
  decide +kernel

end CatalanCore.GNV.Witness
