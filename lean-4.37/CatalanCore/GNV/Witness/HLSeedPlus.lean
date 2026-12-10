module

public import CatalanCore.GNV.Witness.HLCommon
public import CatalanCore.GNV.Witness.SeedPlusCert

/-!
# `hL` for the seed `HLSeedPlus`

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

noncomputable def hlPlusSrc (r : ℕ) : List ℕ := SeedPlus.Lraw.getD r []

theorem HLSeedPlus_b0 : ∀ i ∈ List.range' 0 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b1 : ∀ i ∈ List.range' 24 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b2 : ∀ i ∈ List.range' 48 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b3 : ∀ i ∈ List.range' 72 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b4 : ∀ i ∈ List.range' 96 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b5 : ∀ i ∈ List.range' 120 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b6 : ∀ i ∈ List.range' 144 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b7 : ∀ i ∈ List.range' 168 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b8 : ∀ i ∈ List.range' 192 24, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_b9 : ∀ i ∈ List.range' 216 16, rowL 1 hlPlusSrc i = true := by
  decide +kernel

theorem HLSeedPlus_rows : ∀ r < 232, rowL 1 hlPlusSrc r = true :=
  rows_of_blocks HLSeedPlus_b0 HLSeedPlus_b1 HLSeedPlus_b2 HLSeedPlus_b3 HLSeedPlus_b4 HLSeedPlus_b5 HLSeedPlus_b6 HLSeedPlus_b7 HLSeedPlus_b8 HLSeedPlus_b9

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus in
theorem seedPlus_hL (r c : Fin 232) :
    SeedPlus.Lm r c = lres g239 1429 r.val c +
      (1 : ZMod 1429) * lres g239 1429 (r.val + 1) c := by
  have h := hL_of_rows 1 hlPlusSrc HLSeedPlus_rows r c
  have e : SeedPlus.Lm r c = ((((hlPlusSrc r.val).getD c.val 0 : ℕ)) : ZMod 1429) := by
    rfl
  rw [e]
  refine h.trans ?_
  rw [Nat.cast_one]

#print axioms seedPlus_hL

end CatalanCore.GNV.Witness
