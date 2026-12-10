module

public import CatalanCore.GNV.Witness.RowsLitB
public import CatalanCore.GNV.Witness.RowsLitP
public import CatalanCore.GNV.Witness.RowsLitD

/-!
# Stage A chunk checks: Blist_rel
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

theorem Blist_rel_14 : ∀ j, j < 15 → Blist.getD (210 + j) 0 = redw wR 1429 232 (PFMlist.getD (210 + j) 0 + (1429 - 716) * DFZlist.getD (210 + j) 0) := by
  decide +kernel

theorem Blist_rel_15 : ∀ j, j < 8 → Blist.getD (225 + j) 0 = redw wR 1429 232 (PFMlist.getD (225 + j) 0 + (1429 - 716) * DFZlist.getD (225 + j) 0) := by
  decide +kernel

end CatalanCore.GNV.Witness
