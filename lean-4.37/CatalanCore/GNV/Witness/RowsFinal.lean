module

public import CatalanCore.GNV.Witness.RowsAssemble
public import CatalanCore.GNV.GSeeds

/-!
# Stage A, frozen output (shared by the three G239 seeds)

`Blist` (module `RowsDataB`) is the list of the 233 rows `r = 0, …, 232` of the constant matrix `B = P F_M - 716 D F_Z`
mod 1429 (232 digits each, radix `wR`), one literal each.  `the chunked kernel checks of the `RowsData*` modules prove each literal row from the previous stage; `bres_stage` is the bridge to the
residue of the `N = 1` base matrix used by the seed pencil.
-/

@[expose] public section

set_option linter.deprecated false

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CatalanCore.GNV.Witness

open CatalanCore.Krisman.PrimeDilation.Carry CatalanMeasure.Parametric

/-- Digit `k` of row `r` of the constant matrix `B`. -/
def stageB (r k : ℕ) : ℕ := dig wR (Blist.getD r 0) k

theorem stage_B_gd (r : ℕ) (hr : r < 233) (k : ℕ) (hk : k < 232) :
    Gd (filteredEntryRat g239 0 1 r k) (stageB r k : ZMod 1429) := by
  exact filtered_spec r hr k hk

theorem bres_stage (r : ℕ) (hr : r < 233) (k : Fin g239.n0) :
    bres g239 1429 r k = (stageB r k.val : ZMod 1429) := by
  have hk : k.val < 232 := k.isLt
  have hd : ((filteredEntryRat g239 0 1 r k.val).den : ZMod 1429) ≠ 0 :=
    baseB_den (by norm_num) (by decide) r k
  have h := (stage_B_gd r hr k.val hk).2
  unfold bres
  rw [← red_eq_res hd]
  exact h

end CatalanCore.GNV.Witness
