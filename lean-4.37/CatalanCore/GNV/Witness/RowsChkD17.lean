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

theorem DFZlist_rel_34 : ∀ j, j < 5 → DFZlist.getD (170 + j) 0 = prodW 232 (decode wR 315 (Drow (170 + j))) FZlist := by
  decide +kernel

theorem DFZlist_rel_35 : ∀ j, j < 5 → DFZlist.getD (175 + j) 0 = prodW 232 (decode wR 315 (Drow (175 + j))) FZlist := by
  decide +kernel

end CatalanCore.GNV.Witness
