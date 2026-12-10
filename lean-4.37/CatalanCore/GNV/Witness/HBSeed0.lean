module

public import CatalanCore.GNV.Witness.HLCommon
public import CatalanCore.GNV.Witness.Seed0Final

/-!
# `hB` for the seed `HBSeed0`

One row at a time against the shared words (`HLCommon`), ten blocks, one declaration each.
-/

@[expose] public section

set_option maxRecDepth 8000
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CatalanCore.GNV.Witness

open CatalanMeasure.Parametric

def hbSeed0Src (r : ℕ) : List ℕ := decode Seed0.R 232 (Seed0.Brows.getD r 0)

theorem HBSeed0_b0 : ∀ i ∈ List.range' 0 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b1 : ∀ i ∈ List.range' 24 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b2 : ∀ i ∈ List.range' 48 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b3 : ∀ i ∈ List.range' 72 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b4 : ∀ i ∈ List.range' 96 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b5 : ∀ i ∈ List.range' 120 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b6 : ∀ i ∈ List.range' 144 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b7 : ∀ i ∈ List.range' 168 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b8 : ∀ i ∈ List.range' 192 24, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_b9 : ∀ i ∈ List.range' 216 16, rowB 0 hbSeed0Src i = true := by
  decide +kernel

theorem HBSeed0_rows : ∀ r < 232, rowB 0 hbSeed0Src r = true :=
  rows_of_blocks HBSeed0_b0 HBSeed0_b1 HBSeed0_b2 HBSeed0_b3 HBSeed0_b4 HBSeed0_b5 HBSeed0_b6 HBSeed0_b7 HBSeed0_b8 HBSeed0_b9

theorem seed0_hB (r c : Fin g239.n0) :
    Seed0.Bm r c = bres g239 1429 r.val c +
      (0 : ZMod 1429) * bres g239 1429 (r.val + 1) c := by
  have h := hB_of_rows 0 hbSeed0Src HBSeed0_rows r c
  have e : Seed0.Bm r c = ((((hbSeed0Src r.val).getD c.val 0 : ℕ)) : ZMod 1429) := by
    show ((Seed0.Brows.getD r.val 0 / Seed0.R ^ c.val % Seed0.R : ℕ) : ZMod 1429) = _
    rw [hbSeed0Src, decode_getD _ _ _ _ (show c.val < 232 from c.isLt)]
    rfl
  rw [e]
  refine h.trans ?_
  rw [Nat.cast_zero]

#print axioms seed0_hB

end CatalanCore.GNV.Witness
