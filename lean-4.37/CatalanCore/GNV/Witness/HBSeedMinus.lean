module

public import CatalanCore.GNV.Witness.HLCommon
public import CatalanCore.GNV.Witness.SeedMinusBData
public import CatalanCore.GNV.Witness.SeedMinusGlue

/-!
# `hB` for the seed `HBSeedMinus`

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

noncomputable def hbMinusSrc (r : ℕ) : List ℕ := (SeedMinus.BData.rows.map SeedMinus.Vec.raw).getD r []

theorem HBSeedMinus_b0 : ∀ i ∈ List.range' 0 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b1 : ∀ i ∈ List.range' 24 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b2 : ∀ i ∈ List.range' 48 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b3 : ∀ i ∈ List.range' 72 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b4 : ∀ i ∈ List.range' 96 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b5 : ∀ i ∈ List.range' 120 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b6 : ∀ i ∈ List.range' 144 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b7 : ∀ i ∈ List.range' 168 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b8 : ∀ i ∈ List.range' 192 24, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_b9 : ∀ i ∈ List.range' 216 16, rowB 1428 hbMinusSrc i = true := by
  decide +kernel

theorem HBSeedMinus_rows : ∀ r < 232, rowB 1428 hbMinusSrc r = true :=
  rows_of_blocks HBSeedMinus_b0 HBSeedMinus_b1 HBSeedMinus_b2 HBSeedMinus_b3 HBSeedMinus_b4 HBSeedMinus_b5 HBSeedMinus_b6 HBSeedMinus_b7 HBSeedMinus_b8 HBSeedMinus_b9

theorem seedMinus_hB (r c : Fin g239.n0) :
    SeedMinus.BData.mat r c = bres g239 1429 r.val c +
      (-1 : ZMod 1429) * bres g239 1429 (r.val + 1) c := by
  have this : ((1428 : ℕ) : ZMod 1429) = -1 := by decide
  have h := hB_of_rows 1428 hbMinusSrc HBSeedMinus_rows r c
  have e : SeedMinus.BData.mat r c = ((((hbMinusSrc r.val).getD c.val 0 : ℕ)) : ZMod 1429) := by
    exact SeedMinus.rowMatrix_apply' SeedMinus.BData.rows SeedMinus.BData.rows_length r c
  rw [e]
  refine h.trans ?_
  rw [this]

#print axioms seedMinus_hB

end CatalanCore.GNV.Witness
