module

public import CatalanCore.GNV.Witness.HLCommon
public import CatalanCore.GNV.Witness.SeedPlusCert

/-!
# `hB` for the seed `HBSeedPlus`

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

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus in
noncomputable def hbPlusSrc (r : ℕ) : List ℕ := ((SolveWhole.allRows.map RowCheck.vec).map Vec.raw).getD r []

theorem HBSeedPlus_b0 : ∀ i ∈ List.range' 0 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b1 : ∀ i ∈ List.range' 24 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b2 : ∀ i ∈ List.range' 48 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b3 : ∀ i ∈ List.range' 72 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b4 : ∀ i ∈ List.range' 96 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b5 : ∀ i ∈ List.range' 120 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b6 : ∀ i ∈ List.range' 144 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b7 : ∀ i ∈ List.range' 168 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b8 : ∀ i ∈ List.range' 192 24, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_b9 : ∀ i ∈ List.range' 216 16, rowB 1 hbPlusSrc i = true := by
  decide +kernel

theorem HBSeedPlus_rows : ∀ r < 232, rowB 1 hbPlusSrc r = true :=
  rows_of_blocks HBSeedPlus_b0 HBSeedPlus_b1 HBSeedPlus_b2 HBSeedPlus_b3 HBSeedPlus_b4 HBSeedPlus_b5 HBSeedPlus_b6 HBSeedPlus_b7 HBSeedPlus_b8 HBSeedPlus_b9

theorem seedPlus_hB (r c : Fin 232) :
    SeedPlus.Bm r c = bres g239 1429 r.val c +
      (1 : ZMod 1429) * bres g239 1429 (r.val + 1) c := by
  have h := hB_of_rows 1 hbPlusSrc HBSeedPlus_rows r c
  have e : SeedPlus.Bm r c = ((((hbPlusSrc r.val).getD c.val 0 : ℕ)) : ZMod 1429) := by
    rfl
  rw [e]
  refine h.trans ?_
  rw [Nat.cast_one]

#print axioms seedPlus_hB

end CatalanCore.GNV.Witness
