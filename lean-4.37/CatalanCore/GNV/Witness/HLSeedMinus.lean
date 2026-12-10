module

public import CatalanCore.GNV.Witness.HLCommon
public import CatalanCore.GNV.Witness.SeedMinusLData
public import CatalanCore.GNV.Witness.SeedMinusGlue

/-!
# `hL` for the seed `HLSeedMinus`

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

noncomputable def hlMinusSrc (r : ℕ) : List ℕ := (SeedMinus.LData.rows.map SeedMinus.Vec.raw).getD r []

theorem HLSeedMinus_b0 : ∀ i ∈ List.range' 0 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b1 : ∀ i ∈ List.range' 24 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b2 : ∀ i ∈ List.range' 48 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b3 : ∀ i ∈ List.range' 72 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b4 : ∀ i ∈ List.range' 96 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b5 : ∀ i ∈ List.range' 120 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b6 : ∀ i ∈ List.range' 144 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b7 : ∀ i ∈ List.range' 168 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b8 : ∀ i ∈ List.range' 192 24, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_b9 : ∀ i ∈ List.range' 216 16, rowL 1428 hlMinusSrc i = true := by
  decide +kernel

theorem HLSeedMinus_rows : ∀ r < 232, rowL 1428 hlMinusSrc r = true :=
  rows_of_blocks HLSeedMinus_b0 HLSeedMinus_b1 HLSeedMinus_b2 HLSeedMinus_b3 HLSeedMinus_b4 HLSeedMinus_b5 HLSeedMinus_b6 HLSeedMinus_b7 HLSeedMinus_b8 HLSeedMinus_b9

theorem seedMinus_hL (r c : Fin g239.n0) :
    SeedMinus.LData.mat r c = lres g239 1429 r.val c +
      (-1 : ZMod 1429) * lres g239 1429 (r.val + 1) c := by
  have this : ((1428 : ℕ) : ZMod 1429) = -1 := by decide
  have h := hL_of_rows 1428 hlMinusSrc HLSeedMinus_rows r c
  have e : SeedMinus.LData.mat r c = ((((hlMinusSrc r.val).getD c.val 0 : ℕ)) : ZMod 1429) := by
    exact SeedMinus.rowMatrix_apply' SeedMinus.LData.rows SeedMinus.LData.rows_length r c
  rw [e]
  refine h.trans ?_
  rw [this]

#print axioms seedMinus_hL

end CatalanCore.GNV.Witness
