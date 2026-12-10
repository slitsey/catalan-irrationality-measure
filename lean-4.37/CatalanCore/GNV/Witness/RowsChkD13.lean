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

theorem DFZlist_rel_26 : ∀ j, j < 5 → DFZlist.getD (130 + j) 0 = prodW 232 (decode wR 315 (Drow (130 + j))) FZlist := by
  decide +kernel

theorem DFZlist_rel_27 : ∀ j, j < 5 → DFZlist.getD (135 + j) 0 = prodW 232 (decode wR 315 (Drow (135 + j))) FZlist := by
  decide +kernel

end CatalanCore.GNV.Witness
